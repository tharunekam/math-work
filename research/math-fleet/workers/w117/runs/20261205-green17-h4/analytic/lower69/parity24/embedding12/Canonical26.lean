import Catalogue26
import Canonical24FromEven
import Floor84

/-! An endpoint-sensitive transfer from the sparse 139-cell catalogue to the exact registered H4. -/
namespace Green17Dyadic
open Green17Prefix204 Green17Tight139 Green17Embed12 Green17Embed12.Catalogue

theorem catalogue_population_count (g : Nat → Bool) (n : Nat) : population g n=count g 0 n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [population,count,Nat.zero_add,ih]

theorem h4_iff_26_to_84_from_catalogue (patterns : List (List Nat)) (covers : Covers patterns)
    (excluded : ∀ p∈patterns, Excluded p ∧ Excluded (mirror p))
    (small : Green17ParityBound.RefutesEvenBelow 12) :
    OMA.R_Green14_W_3_17_R1_H1_R1.H4 ↔ H4WithLowerTo84 26 := by
  rw [h4_iff_range_21_to_84]
  constructor
  · intro valid r hr hb low high last penult tail
    exact valid r hr hb (by omega) high last penult tail
  · intro valid r hr hb _ high last penult tail
    let f := extend139 r
    have model : Original278 f := original139 r hr hb
    have cl : Green17Embed12.Coloring f := ⟨model.free,model.hit⟩
    have floors := Green17ParityBound.both_of_even 12 (fun g h => Nat.le_of_not_gt (small g h)) f model
    have e : 12≤population (half f 0) 139 := by
      simpa only [catalogue_population_count,half,Nat.add_zero] using floors.1.1
    have o : 12≤population (half f 1) 139 := by
      simpa only [catalogue_population_count,half] using floors.1.2
    have total := (thirteen_and_twenty_six patterns covers excluded f cl penult last e o).2
    rw [catalogue_population_count] at total
    exact valid r hr hb (Nat.le_trans total (count_le_original_card24 r)) high last penult tail

#print axioms h4_iff_26_to_84_from_catalogue
end Green17Dyadic
