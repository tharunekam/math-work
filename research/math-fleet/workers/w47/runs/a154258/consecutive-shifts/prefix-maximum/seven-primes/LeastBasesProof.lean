module
prelude
public import LeastBase0
public import LeastBase1
public import LeastBase2
import Init.ByCases
import Init.RCases
@[expose] public section
namespace SunA154258.ConsecutiveShifts.LeastBases
open SunA154258.ConsecutiveShifts.PrimeObstructions
open SunA154258.ConsecutiveShifts.ShortPrime

theorem verified : reports.all Report.valid = true := by
  change ((reports.get ⟨0, by decide⟩).valid && ((reports.get ⟨1, by decide⟩).valid && ((reports.get ⟨2, by decide⟩).valid && true))) = true
  simp only [valid0, valid1, valid2, Bool.true_and]

theorem residues_iff (r : Report) (hr : r ∈ reports) (a : Nat) (ha : a<210) :
    sieve r.sample.offsets a = true ↔ a ∈ r.residues := by
  have ok := List.all_eq_true.mp verified r hr
  simp only [Report.valid,Bool.and_eq_true_iff] at ok
  have eq := beq_iff_eq.mp (List.all_eq_true.mp ok.1.1.1 a (List.mem_range.mpr ha))
  simp only [eq,decide_eq_true_eq]

theorem least_base (r : Report) (hr : r ∈ reports) (b : Nat)
    (all : ∀ d ∈ r.sample.offsets, OddPrime (b+d)) : r.sample.base ≤ b := by
  have ok := List.all_eq_true.mp verified r hr
  simp only [Report.valid,Bool.and_eq_true_iff] at ok
  obtain ⟨⟨⟨_,small⟩,valid⟩,covered⟩ := ok
  by_cases done : r.sample.base ≤ b
  · exact done
  · by_cases low : b ≤ 7
    · have fail := List.all_eq_true.mp small b (List.mem_range.mpr (by omega))
      obtain ⟨d,mem,neg⟩ := List.any_eq_true.mp fail
      have pos := (primeCheck_iff _).mpr (all d mem)
      simp [pos] at neg
    · have allowed := sieve_of_primes r.sample.offsets b (by omega) all
      have residue := (residues_iff r hr (b%210) (Nat.mod_lt _ (by decide))).mp allowed
      have row := List.all_eq_true.mp covered (b%210) residue
      have kbd : b/210 < r.sample.base/210+1 := Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt (Nat.lt_of_not_ge done)))
      have active := List.all_eq_true.mp row (b/210) (List.mem_range.mpr kbd)
      have decomp : 210*(b/210)+b%210=b := (Nat.add_comm _ _).trans (Nat.mod_add_div b 210)
      rw [decomp] at active
      simp only [Bool.or_eq_true_iff,decide_eq_true_eq] at active
      rcases active with high | bad
      · exact high
      · obtain ⟨v,vm,eq⟩ := List.any_eq_true.mp bad
        have base : v.candidate = b := beq_iff_eq.mp eq
        have x := List.all_eq_true.mp valid v vm
        simp only [Exclusion.valid,Bool.and_eq_true_iff,decide_eq_true_eq,beq_iff_eq,base] at x
        exact False.elim ((all v.offset x.1.1.1).2.2 v.divisor x.1.1.2 x.1.2 x.2)

theorem first_realization (r : Report) (hr : r ∈ reports) :
    (∀ d ∈ r.sample.offsets, OddPrime (r.sample.base+d)) ∧
    (∀ b, (∀ d ∈ r.sample.offsets, OddPrime (b+d)) → r.sample.base ≤ b) := by
  exact ⟨example_primes r.sample (List.get_mem _ _),least_base r hr⟩

#print axioms residues_iff
#print axioms first_realization
end SunA154258.ConsecutiveShifts.LeastBases
