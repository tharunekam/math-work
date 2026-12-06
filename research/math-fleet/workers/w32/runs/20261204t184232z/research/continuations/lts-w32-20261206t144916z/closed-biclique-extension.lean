import Mathlib

namespace Fleet661

/-- The common open-neighbor set of a collection of vertices. -/
def diskCoverNbr {V : Type*} (E : V → V → Prop) (A : Set V) : Set V :=
  {b | ∀ a ∈ A, E a b}

theorem diskCoverNbr_antitone {V : Type*} (E : V → V → Prop)
    {A B : Set V} (h : A ⊆ B) : diskCoverNbr E B ⊆ diskCoverNbr E A := by
  intro b hb a ha
  exact hb a (h ha)

theorem diskCoverNbr_extensive {V : Type*} (E : V → V → Prop)
    (hE : Symmetric E) (A : Set V) : A ⊆ diskCoverNbr E (diskCoverNbr E A) := by
  intro a ha b hb
  exact hE (hb a ha)

theorem diskCoverNbr_triple {V : Type*} (E : V → V → Prop)
    (hE : Symmetric E) (A : Set V) :
    diskCoverNbr E (diskCoverNbr E (diskCoverNbr E A)) = diskCoverNbr E A := by
  exact le_antisymm (diskCoverNbr_antitone E (diskCoverNbr_extensive E hE A))
    (diskCoverNbr_extensive E hE (diskCoverNbr E A))

/-- Any complete cross-cover pair extends to a closed common-neighbor pair. -/
theorem diskCover_closed_pair {V : Type*} (E : V → V → Prop)
    (hE : Symmetric E) {A B : Set V} (h : B ⊆ diskCoverNbr E A) :
    A ⊆ diskCoverNbr E (diskCoverNbr E A) ∧ B ⊆ diskCoverNbr E A ∧
      diskCoverNbr E (diskCoverNbr E (diskCoverNbr E A)) = diskCoverNbr E A :=
  ⟨diskCoverNbr_extensive E hE A, h, diskCoverNbr_triple E hE A⟩

theorem diskCover_disjoint {V : Type*} (E : V → V → Prop)
    (hE : ∀ a, ¬ E a a) {A B : Set V} (h : B ⊆ diskCoverNbr E A) :
    Disjoint A B := by
  apply Set.disjoint_left.mpr
  intro a ha hb
  exact hE a (h hb a ha)

/-- Primitive here means that the only natural common divisor of all cross weights is one. -/
def diskPrimitive {V : Type*} (w : V → V → ℕ) (A B : Set V) : Prop :=
  ∀ d : ℕ, (∀ a ∈ A, ∀ b ∈ B, d ∣ w a b) → d = 1

theorem diskPrimitive_mono {V : Type*} (w : V → V → ℕ)
    {A B C D : Set V} (hA : A ⊆ C) (hB : B ⊆ D)
    (h : diskPrimitive w A B) : diskPrimitive w C D := by
  intro d hd
  exact h d (fun a ha b hb => hd a (hA ha) b (hB hb))

def diskExampleA : Finset (ℕ × ℕ) := {(0,16), (7,16), (22,16), (29,16)}

def diskExampleB : Finset (ℕ × ℕ) := {(11,3), (11,29), (18,3), (18,29)}

def diskExampleSq (p : (ℕ × ℕ) × (ℕ × ℕ)) : ℕ :=
  (Nat.dist p.1.1 p.2.1)^2 + (Nat.dist p.1.2 p.2.2)^2

/-- Actual complete spectrum of the primitive size-four mask, translated by (16,16). -/
theorem diskExample_spectrum :
    diskExampleA.card = 4 ∧ diskExampleB.card = 4 ∧ Disjoint diskExampleA diskExampleB ∧
      (diskExampleA.product diskExampleB).image diskExampleSq =
        ({185, 290, 493} : Finset ℕ) := by
  decide

theorem diskExample_divisors :
    (5 ∣ (185 : ℕ) ∧ 37 ∣ (185 : ℕ)) ∧
    (5 ∣ (290 : ℕ) ∧ 29 ∣ (290 : ℕ)) ∧
    (17 ∣ (493 : ℕ) ∧ 29 ∣ (493 : ℕ)) ∧
      Nat.gcd (Nat.gcd 185 290) 493 = 1 := by
  decide

end Fleet661
