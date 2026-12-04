/-
SPDX-License-Identifier: Apache-2.0

Concrete four-level shortlex realization of the two prescribed shapes.
Every output is an actual member of its supplied large word family.
This is the one-vertex extraction, before merging two physical streams.
-/
import W19ForestExtraction

namespace W19FourLevelExtraction
open Ordinal W19FreedomBounds W19BoundedFreedom W19ShortlexFreedom W19MarkedForest W19ForestExtraction

noncomputable section

abbrev α (j : ℕ) : Ordinal.{0} := (ω : Ordinal.{0}) ^ ((ω : Ordinal.{0}) ^ j)

theorem alpha_zero : α 0 = ω := by simp [α]

theorem alpha_succ (j : ℕ) : α (j+1) = (α j) ^ (ω : Ordinal.{0}) := by
  simp only [α,pow_succ,Ordinal.opow_mul]

theorem alpha_big (j : ℕ) : 1 < α j :=
  Ordinal.one_lt_opow.mpr ⟨Ordinal.one_lt_omega0,(pow_pos Ordinal.omega0_pos j).ne'⟩

theorem alpha_two (j : ℕ) : 2 ≤ α j := by
  have h := Order.succ_le_of_lt (alpha_big j)
  simpa only [Order.succ_eq_add_one,show (1 : Ordinal.{0}) + 1 = 2 by norm_num] using h

theorem alpha_principal (j : ℕ) : IsPrincipal (· * ·) (α j) := by
  simpa only [α,Ordinal.opow_natCast] using Ordinal.isPrincipal_mul_omega0_opow_opow (j : Ordinal.{0})

def Proper (K : ℕ) : (h : ℕ) → Shape h → Prop
  | 0, _ => True
  | h+1, cs => cs ≠ [] ∧ cs.length < K ∧ ∀ c ∈ cs, Proper K h c

def Budget (K j h : ℕ) {A : Type} [LinearOrder A] [WellFoundedLT A]
    (m : Model (h+1) A) : Prop := ∀ (S : Set A) (cs : List (Shape h)),
      Proper K (h+1) cs → (α j) ^ cs.length < typeLT S → Builds m S cs

theorem base_budget (K : ℕ) : Budget K 0 0 (wordModel leafModel) := by
  intro S cs hproper hlarge
  rcases cs with _ | ⟨c,cs⟩
  · exact (hproper.1 rfl).elim
  · apply builds_natural_word S c cs
    simpa only [alpha_zero,List.length_cons,Ordinal.opow_natCast] using hlarge

/-- An entire finite list of child shapes is recovered from a uniform
smaller threshold. Each child threshold compares its real arity with K. -/
theorem next_budget (K j h : ℕ) (hK : 0 < K) {A : Type} [LinearOrder A] [WellFoundedLT A]
    [Fact (2 ≤ typeLT A)] (m : Model (h+1) A) (ht : typeLT A = α (j+1))
    (prev : Budget K j h m) : Budget K (j+1) (h+1) (wordModel m) := by
  intro S fs hproper hlarge
  rcases fs with _ | ⟨c,cs⟩
  · exact (hproper.1 rfl).elim
  · let a : Ordinal.{0} := ω ^ (j+1 : ℕ)
    let b : Ordinal.{0} := ((ω : Ordinal.{0}) ^ j) * (K : Ordinal.{0})
    have he : (ω : Ordinal.{0}) ^ b = (α j) ^ K := (omegaPower_natPow _ _).symm
    have hb : 1 < (ω : Ordinal.{0}) ^ b := by
      rw [he]
      simpa only [pow_zero] using natPow_lt_natPow (alpha_big j) hK
    have hba : (ω : Ordinal.{0}) ^ b < α (j+1) := by
      rw [he,alpha_succ,← Ordinal.opow_natCast]
      exact (Ordinal.opow_lt_opow_iff_right (alpha_big j)).mpr (Ordinal.natCast_lt_omega0 K)
    apply builds_upper_word m a b ht (alpha_big (j+1)) hb hba (alpha_principal _) S c cs hlarge
    intro d hd J hJ
    have hd' : Proper K (h+1) d := hproper.2.2 d hd
    exact prev J d hd' ((natPow_lt_natPow (alpha_big j) hd'.2.1).trans_le (he ▸ hJ))

abbrev W1 := Word ℕ
abbrev W2 := Word W1
abbrev W3 := Word W2
abbrev W4 := Word W3

abbrev m1 := wordModel leafModel
abbrev m2 := wordModel m1
abbrev m3 := wordModel m2
abbrev m4 := wordModel m3

theorem typeW1 : typeLT W1 = α 1 := by
  rw [show typeLT W1 = (typeLT ℕ) ^ (ω : Ordinal) from Word.orderType,Ordinal.type_nat_lt,alpha_succ,alpha_zero]
instance fact1 : Fact (2 ≤ typeLT W1) := ⟨typeW1 ▸ alpha_two 1⟩
theorem typeW2 : typeLT W2 = α 2 := by rw [show typeLT W2 = (typeLT W1) ^ (ω : Ordinal) from Word.orderType,typeW1,alpha_succ 1]
instance fact2 : Fact (2 ≤ typeLT W2) := ⟨typeW2 ▸ alpha_two 2⟩
theorem typeW3 : typeLT W3 = α 3 := by rw [show typeLT W3 = (typeLT W2) ^ (ω : Ordinal) from Word.orderType,typeW2,alpha_succ 2]
instance fact3 : Fact (2 ≤ typeLT W3) := ⟨typeW3 ▸ alpha_two 3⟩
theorem typeW4 : typeLT W4 = α 4 := by rw [show typeLT W4 = (typeLT W3) ^ (ω : Ordinal) from Word.orderType,typeW3,alpha_succ 3]

theorem budget_four : Budget 7 3 3 m4 := by
  exact next_budget 7 2 2 (by decide) m3 typeW3
    (next_budget 7 1 1 (by decide) m2 typeW2
      (next_budget 7 0 0 (by decide) m1 typeW1 (base_budget 7)))

abbrev L : Shape 1 := [PUnit.unit]
abbrev D2 : Shape 2 := [L]
abbrev P2 : Shape 2 := [L,L]
abbrev D3 : Shape 3 := [D2]
abbrev shapeA : Shape 4 := [D3,[P2,D2],[D2,P2]]
abbrev shapeB : Shape 4 := [D3,[[[PUnit.unit,PUnit.unit,PUnit.unit,PUnit.unit,PUnit.unit]]]]

theorem properA : Proper 7 4 shapeA := by simp [Proper,shapeA,D3,P2,D2,L]
theorem properB : Proper 7 4 shapeB := by simp [Proper,shapeB,D3,D2,L]
theorem weightA : weight 4 shapeA = 7 := rfl
theorem weightB : weight 4 shapeB = 6 := rfl

theorem builds_A (S : Set W4) (hS : typeLT S = α 4) : Builds m4 S shapeA := by
  apply budget_four S shapeA properA
  rw [hS,alpha_succ 3,← Ordinal.opow_natCast]
  exact (Ordinal.opow_lt_opow_iff_right (alpha_big 3)).mpr (Ordinal.natCast_lt_omega0 _)

theorem builds_B (S : Set W4) (hS : typeLT S = α 4) : Builds m4 S shapeB := by
  apply budget_four S shapeB properB
  rw [hS,alpha_succ 3,← Ordinal.opow_natCast]
  exact (Ordinal.opow_lt_opow_iff_right (alpha_big 3)).mpr (Ordinal.natCast_lt_omega0 _)

end
end W19FourLevelExtraction
