prelude
import Init.Classical
import Init.Data.Fin.Basic

namespace W247.PlaneCertificate

universe u

variable {Point : Type u}

/-- A consequence holds at every point obtainable by repeatedly completing a known line. -/
def LineClosed (line : Point → Point → Point → Prop) (region : Point → Prop) : Prop :=
  ∀ ⦃a b c⦄, line a b c → region a → region b → region c

def Generated (line : Point → Point → Point → Prop) (seed : Point → Prop) (p : Point) : Prop :=
  ∀ (region : Point → Prop), LineClosed line region → (∀ x, seed x → region x) → region p

def MissingLine (line : Point → Point → Point → Prop) (a b c : Point) : Prop :=
  a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ¬ line a b c

def Seed3 (a b c x : Point) : Prop := x = a ∨ x = b ∨ x = c

/-- These are precisely the line closure, triangle generation and cardinal bound used below. -/
structure Plane (line : Point → Point → Point → Prop) (region : Point → Prop) : Prop where
  closed : LineClosed line region
  generates : ∀ ⦃a b c⦄, region a → region b → region c →
    MissingLine line a b c → ∀ x, region x → Generated line (Seed3 a b c) x
  bound : ∀ f : Fin 14 → Point, (∀ ⦃i j⦄, f i = f j → i = j) → (∀ i, region (f i)) → False

variable {line : Point → Point → Point → Prop} {A B : Point → Prop} {a b c d : Point}

theorem tripleSubset (ha : B a) (hb : B b) (hc : B c) :
    ∀ x, Seed3 a b c x → B x := by
  intro x h
  cases h with
  | inl e => exact e.symm ▸ ha
  | inr h =>
    cases h with
    | inl e => exact e.symm ▸ hb
    | inr e => exact e.symm ▸ hc

theorem generatedInto (hB : LineClosed line B) (hab : ∀ x, A x → B x) :
    ∀ p, Generated line A p → B p :=
  fun _ h => h B hB hab

/-- A triangle already known to be noncollinear forces equality of the two containing planes. -/
theorem commonTriangle (pA : Plane line A) (pB : Plane line B)
    (h : MissingLine line a b c)
    (aa : A a) (ab : A b) (ac : A c) (ba : B a) (bb : B b) (bc : B c) :
    ∀ x, A x ↔ B x :=
  fun x => ⟨fun ax => pA.generates aa ab ac h x ax B pB.closed (tripleSubset ba bb bc),
            fun bx => pB.generates ba bb bc h x bx A pA.closed (tripleSubset aa ab ac)⟩

/-- Two planes with four distinct common points coincide. -/
theorem commonFour (pA : Plane line A) (pB : Plane line B)
    (unique : ∀ ⦃u v s t⦄, u ≠ v → line u v s → line u v t → s = t)
    (nab : a ≠ b) (nac : a ≠ c) (nbc : b ≠ c)
    (nad : a ≠ d) (nbd : b ≠ d) (ncd : c ≠ d)
    (aa : A a) (ab : A b) (ac : A c) (ad : A d)
    (ba : B a) (bb : B b) (bc : B c) (bd : B d) : ∀ x, A x ↔ B x := by
  cases Classical.em (line a b c) with
  | inl hc =>
    have hd : ¬ line a b d := fun h => ncd (unique nab hc h)
    exact commonTriangle pA pB ⟨nab,nad,nbd,hd⟩ aa ab ad ba bb bd
  | inr hc => exact commonTriangle pA pB ⟨nab,nac,nbc,hc⟩ aa ab ac ba bb bc

/-- Dependence may be certified by line closure from two smaller fragments of the planes. -/
theorem forcedIntersectionLine {U V : Point → Prop} (pA : Plane line A) (pB : Plane line B)
    (hu : ∀ x, U x → A x) (hv : ∀ x, V x → B x)
    (nab : a ≠ b) (nac : a ≠ c) (nbc : b ≠ c)
    (aa : A a) (ab : A b) (ac : A c) (ba : B a) (bb : B b) (bc : B c)
    (f : Fin 14 → Point) (injective : ∀ ⦃i j⦄, f i = f j → i = j)
    (overflow : ∀ i, Generated line (fun x => U x ∨ V x) (f i)) : line a b c := by
  cases Classical.em (line a b c) with
  | inl h => exact h
  | inr h =>
    have eqv := commonTriangle pA pB ⟨nab,nac,nbc,h⟩ aa ab ac ba bb bc
    have incl : ∀ x, U x ∨ V x → A x := fun x hx => Or.elim hx (hu x) (fun y => (eqv x).2 (hv x y))
    exact False.elim (pA.bound f injective (fun i => (overflow i) A pA.closed incl))

#print axioms W247.PlaneCertificate.commonFour
#print axioms W247.PlaneCertificate.forcedIntersectionLine

end W247.PlaneCertificate
