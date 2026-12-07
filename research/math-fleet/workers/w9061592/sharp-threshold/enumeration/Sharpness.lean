import Mathlib

/-! An eight-point table satisfying the registered hypotheses with exactly one
witness. This research example is independent of the submitted proof. -/

namespace EightSharpness

abbrev P := Fin 8

def sign (i j k : P) : Bool :=
  (0xb85ca0bd4ff94c : ℕ).testBit (k.val.choose 3 + j.val.choose 2 + i.val)

def witness : Finset P := {0, 1, 2, 3, 5}

abbrev monochrome (S : Finset P) (b : Bool) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, i < j → j < k → sign i j k = b

abbrev polygon (S : Finset P) : Prop :=
  ∀ j ∈ S, ¬ ((∃ i ∈ S, ∃ k ∈ S, i < j ∧ j < k ∧ sign i j k = false) ∧
                (∃ a ∈ S, ∃ c ∈ S, a < j ∧ j < c ∧ sign a j c = true))

private abbrev sets (n : ℕ) : Finset (Finset P) := Finset.powersetCard n Finset.univ

set_option maxRecDepth 10000
set_option maxHeartbeats 0

theorem orientation : ∀ a b c d : P, a < b → b < c → c < d →
    (sign a b c = sign a b d ∧ sign a b d = sign a c d) ∨
    (sign a b c = sign a b d ∧ sign a c d = sign b c d) ∨
    (sign a b d = sign a c d ∧ sign a c d = sign b c d) := by decide +kernel

theorem four_cap_free : ¬ ∃ D : Finset P, D.card=4 ∧ monochrome D false := by
  have table : ∀ D ∈ sets 4, ¬ monochrome D false := by decide +kernel
  rintro ⟨D,hD,hm⟩
  exact table D (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hD⟩) hm

theorem five_cup_free : ¬ ∃ D : Finset P, D.card=5 ∧ monochrome D true := by
  have table : ∀ D ∈ sets 5, ¬ monochrome D true := by decide +kernel
  rintro ⟨D,hD,hm⟩
  exact table D (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hD⟩) hm

theorem polygon_iff (S : Finset P) (hS : S.card=5) : polygon S ↔ S=witness := by
  have table : ∀ D ∈ sets 5, polygon D ↔ D=witness := by decide +kernel
  exact table S (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hS⟩)

theorem unique_polygon : ∃! S : Finset P, S.card=5 ∧ polygon S := by
  have hc : witness.card=5 := by decide +kernel
  exact ⟨witness,⟨hc,(polygon_iff witness hc).mpr rfl⟩,
    fun S h => (polygon_iff S h.1).mp h.2⟩

end EightSharpness

#print axioms EightSharpness.unique_polygon
