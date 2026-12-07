import AdmissibleIncrement
import Mathlib.Data.Finset.Card

/-! Uniform translation counts for extremal admissible templates, including
the first and last possible site. All counts concern finite integer sets. -/
namespace WheelTemplate
open WheelAdmissible

def shifts (E : Finset ℕ) (B h : ℕ) : Finset ℕ :=
  (Finset.Icc 1 B).filter (fun a => a+h ∈ E)

def slots (E : Finset ℕ) (a K : ℕ) : Finset ℕ :=
  (Finset.range K).filter (fun h => a+h ∈ E)

/-- Every element strictly above h gives one valid shift and conversely. -/
theorem shifts_card {E : Finset ℕ} {B : ℕ} (inside : E ⊆ Finset.Icc 1 B) (h : ℕ) :
    (shifts E B h).card = (E.filter (fun n => h<n)).card := by
  apply Nat.le_antisymm
  · apply Finset.card_le_card_of_injOn (fun a : ℕ => a+h)
    · intro a ha
      obtain ⟨bounds,occurs⟩ := Finset.mem_filter.mp ha
      have positive := (Finset.mem_Icc.mp bounds).1
      exact Finset.mem_filter.mpr ⟨occurs,by omega⟩
    · intro a _ b _ same
      change a+h=b+h at same
      omega
  · apply Finset.card_le_card_of_injOn (fun n : ℕ => n-h)
    · intro n hn
      obtain ⟨member,large⟩ := Finset.mem_filter.mp hn
      have upto := (Finset.mem_Icc.mp (inside member)).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,
        by simpa only [Nat.sub_add_cancel large.le] using member⟩
    · intro i hi j hj same
      have i_big := (Finset.mem_filter.mp hi).2
      have j_big := (Finset.mem_filter.mp hj).2
      change i-h=j-h at same
      omega

/-- Missing low endpoints cost at most one translate per possible endpoint. -/
theorem all_slot_lower {E : Finset ℕ} {B : ℕ} (inside : E ⊆ Finset.Icc 1 B) (h : ℕ) :
    E.card ≤ (shifts E B h).card+h := by
  classical
  let low := E.filter (fun n => n≤h)
  have low_sub : low ⊆ E := fun _ hn => (Finset.mem_filter.mp hn).1
  have small : low.card ≤ (Finset.range h).card := by
    apply Finset.card_le_card_of_injOn (fun n : ℕ => n-1)
    · intro n hn
      have pos := (Finset.mem_Icc.mp (inside (low_sub hn))).1
      have bound : n≤h := (Finset.mem_filter.mp hn).2
      exact Finset.mem_range.mpr (by omega)
    · intro n hn m hm same
      have pn := (Finset.mem_Icc.mp (inside (low_sub hn))).1
      have pm := (Finset.mem_Icc.mp (inside (low_sub hm))).1
      change n-1=m-1 at same
      omega
  rw [Finset.card_range] at small
  have parts : E \ low = E.filter (fun n => h<n) := by
    ext n
    by_cases hn : n ∈ E <;> simp [low,hn]
  have diff := Finset.card_sdiff_of_subset low_sub
  rw [parts,← shifts_card inside h] at diff
  have le := Finset.card_le_card low_sub
  omega

/-- Translating a template back to a slot window and thinning arbitrarily
preserve admissibility, even for primes dividing its cardinality or width. -/
theorem thinned_slots_admissible {E T : Finset ℕ} {a K : ℕ} (good : Admissible E)
    (sub : T ⊆ slots E a K) : Admissible T := by
  intro p hp
  obtain ⟨r,_,missing⟩ := good p hp
  let value := r+(p-a%p)
  have aligned : value+a ≡ r [MOD p] := by
    have eq := (Nat.mod_modEq a p).symm.add_left value
    have bound := (Nat.mod_lt a hp.pos).le
    rw [show value+a%p=r+p by dsimp [value]; omega] at eq
    exact eq.trans (Nat.add_modEq_left_iff.mpr dvd_rfl)
  refine ⟨value%p,Nat.mod_lt _ hp.pos,?_⟩
  intro h hh bad
  have inside := (Finset.mem_filter.mp (sub hh)).2
  apply missing (a+h) inside
  have moved := (bad.add_right a).trans (((Nat.mod_modEq value p).add_right a).trans aligned)
  simpa only [Nat.add_comm h a] using moved

noncomputable def maximalAdmissible (B : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ E : Finset ℕ, E ⊆ Finset.Icc 1 B ∧ E.card=k ∧ Admissible E}

/-- One maximizing template supplies the simultaneous lower bound at all
slots, and every translated and thinned slot collection remains admissible. -/
theorem optimal_template (B : ℕ) :
    ∃ E : Finset ℕ, E ⊆ Finset.Icc 1 B ∧ E.card=maximalAdmissible B ∧
      (∀ h, maximalAdmissible B ≤ (shifts E B h).card+h) ∧
      ∀ (a K : ℕ) (T : Finset ℕ), T ⊆ slots E a K → Admissible T := by
  let choices : Set ℕ := {k | ∃ E : Finset ℕ, E ⊆ Finset.Icc 1 B ∧ E.card=k ∧ Admissible E}
  have empty : Admissible (∅ : Finset ℕ) := by
    intro p hp
    exact ⟨0,hp.pos,by simp⟩
  have nonempty : choices.Nonempty := ⟨0,∅,Finset.empty_subset _,by simp,empty⟩
  have bounded : BddAbove choices := by
    refine ⟨(Finset.Icc 1 B).card,?_⟩
    rintro k ⟨E,inside,rfl,_⟩
    exact Finset.card_le_card inside
  obtain ⟨E,inside,card,good⟩ := Nat.sSup_mem (s:=choices) nonempty bounded
  have exact_card : E.card=maximalAdmissible B := card
  exact ⟨E,inside,exact_card,fun h => exact_card ▸ all_slot_lower inside h,
    fun _ _ _ sub => thinned_slots_admissible good sub⟩

#print axioms shifts_card
#print axioms all_slot_lower
#print axioms thinned_slots_admissible
#print axioms optimal_template
end WheelTemplate
