/-
SPDX-License-Identifier: Apache-2.0
Four word layers over a shifted ordinal alphabet. A rich bottom-letter
set need only be infinite; its ambient countable alphabet may have large type.
-/
import W19SuffixAlphabet
namespace W19SuffixBudget
open Ordinal Set W19FreedomProgram W19BoundedFreedom W19ShortlexFreedom W19FreedomBounds
open W19MarkedForest W19ForestExtraction W19SuffixAlphabet W19FourLevelExtraction

noncomputable section

abbrev expn (δ : Ordinal.{0}) (j : ℕ) : Ordinal.{0} := (ω : Ordinal.{0}) ^ (δ+(j : Ordinal.{0}))
abbrev rank (δ : Ordinal.{0}) (j : ℕ) : Ordinal.{0} := (ω : Ordinal.{0}) ^ (expn δ j)

theorem rank_succ (δ : Ordinal.{0}) (j : ℕ) : rank δ (j+1) = (rank δ j) ^ (ω : Ordinal.{0}) := by
  simp only [rank,expn,Nat.cast_add,Nat.cast_one,← add_assoc,Ordinal.opow_add_one,Ordinal.opow_mul]

theorem rank_big (δ : Ordinal.{0}) (j : ℕ) : 1 < rank δ j :=
  Ordinal.one_lt_opow.mpr ⟨Ordinal.one_lt_omega0,Ordinal.opow_ne_zero _ Ordinal.omega0_ne_zero⟩

theorem rank_two (δ : Ordinal.{0}) (j : ℕ) : 2 ≤ rank δ j := by
  have h := Order.succ_le_of_lt (rank_big δ j)
  simpa only [Order.succ_eq_add_one,show (1 : Ordinal.{0}) + 1 = 2 by norm_num] using h

theorem rank_principal (δ : Ordinal.{0}) (j : ℕ) : IsPrincipal (· * ·) (rank δ j) :=
  Ordinal.isPrincipal_mul_omega0_opow_opow _

theorem rank_zero_gt (δ : Ordinal.{0}) (hδ : 0 < δ) : (ω : Ordinal.{0}) < rank δ 0 := by
  have h : 1 < expn δ 0 := Ordinal.one_lt_opow.mpr ⟨Ordinal.one_lt_omega0,by simpa using hδ.ne'⟩
  simpa only [Ordinal.opow_one] using (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).mpr h

abbrev Input (δ : Ordinal.{0}) := (rank δ 0).ToType

theorem typeInput (δ : Ordinal.{0}) : typeLT (Input δ) = rank δ 0 := Ordinal.type_toType _
instance fact0 (δ : Ordinal.{0}) : Fact (2 ≤ typeLT (Input δ)) := ⟨by rw [typeInput]; exact rank_two δ 0⟩

theorem typeTower1 (δ : Ordinal.{0}) : typeLT (Tower1 (Input δ)) = rank δ 1 := by
  rw [show typeLT (Tower1 (Input δ)) = (typeLT (Input δ)) ^ (ω : Ordinal) from Word.orderType,
    typeInput,rank_succ δ 0]
instance fact1 (δ : Ordinal.{0}) : Fact (2 ≤ typeLT (Tower1 (Input δ))) := ⟨typeTower1 δ ▸ rank_two δ 1⟩
theorem typeTower2 (δ : Ordinal.{0}) : typeLT (Tower2 (Input δ)) = rank δ 2 := by
  rw [show typeLT (Tower2 (Input δ)) = (typeLT (Tower1 (Input δ))) ^ (ω : Ordinal) from Word.orderType,
    typeTower1,rank_succ δ 1]
instance fact2 (δ : Ordinal.{0}) : Fact (2 ≤ typeLT (Tower2 (Input δ))) := ⟨typeTower2 δ ▸ rank_two δ 2⟩
theorem typeTower3 (δ : Ordinal.{0}) : typeLT (Tower3 (Input δ)) = rank δ 3 := by
  rw [show typeLT (Tower3 (Input δ)) = (typeLT (Tower2 (Input δ))) ^ (ω : Ordinal) from Word.orderType,
    typeTower2,rank_succ δ 2]
instance fact3 (δ : Ordinal.{0}) : Fact (2 ≤ typeLT (Tower3 (Input δ))) := ⟨typeTower3 δ ▸ rank_two δ 3⟩
theorem typeTower4 (δ : Ordinal.{0}) : typeLT (Tower4 (Input δ)) = rank δ 4 := by
  rw [show typeLT (Tower4 (Input δ)) = (typeLT (Tower3 (Input δ))) ^ (ω : Ordinal) from Word.orderType,
    typeTower3,rank_succ δ 3]

theorem input_code (δ : Ordinal.{0}) (hδ : δ.card ≤ Cardinal.aleph0) :
    ∃ c : Input δ → ℕ, Function.Injective c := by
  have hcount : Countable (Input δ) := Cardinal.mk_le_aleph0_iff.mp (by
    simpa [Input,rank,expn] using (W19OrdinalFrontier.countable_omega_power_iff _).mpr
      ((W19OrdinalFrontier.countable_omega_power_iff δ).mpr hδ))
  exact Countable.exists_injective_nat _

def Budget (δ : Ordinal.{0}) (K j h : ℕ) {A : Type} [LinearOrder A] [WellFoundedLT A]
    (m : Model (h+1) A) : Prop := ∀ (S : Set A) (cs : List (Shape h)),
      Proper K (h+1) cs → (rank δ j) ^ cs.length < typeLT S → Builds m S cs

theorem base (δ : Ordinal.{0}) (hδ : 0 < δ) (K : ℕ) (code : Input δ → ℕ)
    (hi : Function.Injective code) : Budget δ K 0 0 (wordModel (atom code)) := by
  intro S cs hp hl
  rcases cs with _ | ⟨c,cs⟩
  · exact (hp.1 rfl).elim
  · apply builds_upper_word (atom code) (expn δ 0) (1 : Ordinal.{0}) (typeInput δ)
      (rank_big δ 0) (by simpa only [Ordinal.opow_one] using Ordinal.one_lt_omega0)
      (by simpa only [Ordinal.opow_one] using rank_zero_gt δ hδ) (rank_principal δ 0) S c cs hl
    intro d _ J hJ
    exact builds_atom code hi J (by simpa only [Ordinal.opow_one] using hJ) d

theorem step (δ : Ordinal.{0}) (K j h : ℕ) (hK : 0 < K) {A : Type} [LinearOrder A] [WellFoundedLT A]
    [Fact (2 ≤ typeLT A)] (m : Model (h+1) A) (ht : typeLT A = rank δ (j+1))
    (prev : Budget δ K j h m) : Budget δ K (j+1) (h+1) (wordModel m) := by
  intro S fs hp hlarge
  rcases fs with _ | ⟨c,cs⟩
  · exact (hp.1 rfl).elim
  · let b : Ordinal.{0} := (expn δ j) * (K : Ordinal.{0})
    have he : (ω : Ordinal.{0}) ^ b = (rank δ j) ^ K := (omegaPower_natPow _ _).symm
    have hb : 1 < (ω : Ordinal.{0}) ^ b := by
      rw [he]
      simpa only [pow_zero] using natPow_lt_natPow (rank_big δ j) hK
    have hba : (ω : Ordinal.{0}) ^ b < rank δ (j+1) := by
      rw [he,rank_succ,← Ordinal.opow_natCast]
      exact (Ordinal.opow_lt_opow_iff_right (rank_big δ j)).mpr (Ordinal.natCast_lt_omega0 K)
    apply builds_upper_word m (expn δ (j+1)) b ht (rank_big δ (j+1)) hb hba
      (rank_principal δ _) S c cs hlarge
    intro d hd J hJ
    have hg := hp.2.2 d hd
    exact prev J d hg ((natPow_lt_natPow (rank_big δ j) hg.2.1).trans_le (he ▸ hJ))

theorem budget_three (δ : Ordinal.{0}) (hδ : 0 < δ) (c : Input δ → ℕ) (hc : Function.Injective c) :
    Budget δ 7 2 2 (wordModel (wordModel (wordModel (atom c)))) :=
  step δ 7 1 1 (by decide) _ (typeTower2 δ)
    (step δ 7 0 0 (by decide) _ (typeTower1 δ) (base δ hδ 7 c hc))

end
end W19SuffixBudget
