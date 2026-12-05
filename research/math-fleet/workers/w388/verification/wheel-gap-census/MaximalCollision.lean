prelude
import Init.Omega
import Init.Data.Nat.Coprime
import Init.Data.List.Nat.Range
import Init.Data.List.Lemmas

namespace Wheel73

def oldPeriod : Nat := 557940830126698960967415390
def start : Nat := 7749922993964328243187816621

private abbrev Good (i : Nat) : Prop := i=0 ∨ i=10 ∨ i=156 ∨ i=190

private abbrev ExcludedClass (i : Nat) : Prop :=
        i%2=1 ∨
        i%3=2 ∨
        i%5=4 ∨
        i%7=4 ∨
        i%11=8 ∨
        i%13=9 ∨
        i%17=6 ∨
        i%19=17 ∨
        i%23=5 ∨
        i%29=20 ∨
        i%31=8 ∨
        i%37=16 ∨
        i%41=25 ∨
        i%43=39 ∨
        i%47=12 ∨
        i%53=19 ∨
        i%59=42 ∨
        i%61=58 ∨
        i%67=9 ∨
        i%71=67

private def rowOK (i : Nat) : Bool := decide (Good i ∨ ExcludedClass i)

private theorem in_block {i lo len : Nat}
    (check : (List.range' lo len).all rowOK = true)
    (loBound : lo ≤ i) (hiBound : i < lo+len) : rowOK i :=
  List.all_eq_true.mp check i (List.mem_range'_1.mpr ⟨loBound,hiBound⟩)

private theorem rows (i : Nat) (hi : i ≤ 190) : rowOK i := by
  by_cases h0 : i < 16
  · exact in_block (lo := 0) (len := 16) (by decide) (by omega) (by omega)
  by_cases h16 : i < 32
  · exact in_block (lo := 16) (len := 16) (by decide) (by omega) (by omega)
  by_cases h32 : i < 48
  · exact in_block (lo := 32) (len := 16) (by decide) (by omega) (by omega)
  by_cases h48 : i < 64
  · exact in_block (lo := 48) (len := 16) (by decide) (by omega) (by omega)
  by_cases h64 : i < 80
  · exact in_block (lo := 64) (len := 16) (by decide) (by omega) (by omega)
  by_cases h80 : i < 96
  · exact in_block (lo := 80) (len := 16) (by decide) (by omega) (by omega)
  by_cases h96 : i < 112
  · exact in_block (lo := 96) (len := 16) (by decide) (by omega) (by omega)
  by_cases h112 : i < 128
  · exact in_block (lo := 112) (len := 16) (by decide) (by omega) (by omega)
  by_cases h128 : i < 144
  · exact in_block (lo := 128) (len := 16) (by decide) (by omega) (by omega)
  by_cases h144 : i < 160
  · exact in_block (lo := 144) (len := 16) (by decide) (by omega) (by omega)
  by_cases h160 : i < 176
  · exact in_block (lo := 160) (len := 16) (by decide) (by omega) (by omega)
  exact in_block (lo := 176) (len := 15) (by decide) (by omega) (by omega)

private theorem forbid {i : Nat} (unit : (start+i).Coprime oldPeriod) (p r : Nat)
    (proper : 1 < p) (factor : p ∣ oldPeriod) (offset : (start%p + r)%p = 0)
    (congruent : i%p = r) : False := by
  have modZero : (start+i)%p = 0 := by rw [Nat.add_mod, congruent]; exact offset
  exact Nat.not_coprime_of_dvd_of_dvd proper (Nat.dvd_of_mod_eq_zero modZero) factor unit

theorem old_unit_offset_iff (i : Nat) (hi : i ≤ 190) :
    (start+i).Coprime oldPeriod ↔ i=0 ∨ i=10 ∨ i=156 ∨ i=190 := by
  constructor
  · intro unit
    have row : Good i ∨ ExcludedClass i := of_decide_eq_true (rows i hi)
    rcases row with answer | excluded
    · exact answer
    · exfalso
      rcases excluded with h2 | h3 | h5 | h7 | h11 | h13 | h17 | h19 | h23 | h29 | h31 | h37 | h41 | h43 | h47 | h53 | h59 | h61 | h67 | h71
      · exact forbid unit 2 1 (by decide) (by decide) (by decide) h2
      · exact forbid unit 3 2 (by decide) (by decide) (by decide) h3
      · exact forbid unit 5 4 (by decide) (by decide) (by decide) h5
      · exact forbid unit 7 4 (by decide) (by decide) (by decide) h7
      · exact forbid unit 11 8 (by decide) (by decide) (by decide) h11
      · exact forbid unit 13 9 (by decide) (by decide) (by decide) h13
      · exact forbid unit 17 6 (by decide) (by decide) (by decide) h17
      · exact forbid unit 19 17 (by decide) (by decide) (by decide) h19
      · exact forbid unit 23 5 (by decide) (by decide) (by decide) h23
      · exact forbid unit 29 20 (by decide) (by decide) (by decide) h29
      · exact forbid unit 31 8 (by decide) (by decide) (by decide) h31
      · exact forbid unit 37 16 (by decide) (by decide) (by decide) h37
      · exact forbid unit 41 25 (by decide) (by decide) (by decide) h41
      · exact forbid unit 43 39 (by decide) (by decide) (by decide) h43
      · exact forbid unit 47 12 (by decide) (by decide) (by decide) h47
      · exact forbid unit 53 19 (by decide) (by decide) (by decide) h53
      · exact forbid unit 59 42 (by decide) (by decide) (by decide) h59
      · exact forbid unit 61 58 (by decide) (by decide) (by decide) h61
      · exact forbid unit 67 9 (by decide) (by decide) (by decide) h67
      · exact forbid unit 71 67 (by decide) (by decide) (by decide) h71
  · intro answer
    rcases answer with h0 | h10 | h156 | h190 <;> subst i <;> decide

theorem new_unit_offset_iff (i : Nat) (hi : i ≤ 190) :
    (start+i).Coprime (oldPeriod*73) ↔ i=0 ∨ i=190 := by
  rw [Nat.coprime_mul_iff_right, old_unit_offset_iff i hi]
  by_cases h0 : i=0
  · subst i
    decide
  by_cases h10 : i=10
  · subst i
    decide
  by_cases h156 : i=156
  · subst i
    decide
  by_cases h190 : i=190
  · subst i
    decide
  simp [h0, h10, h156, h190]

theorem two_removed : (start+10)%73 = 0 ∧ (start+156)%73 = 0 := by decide

#print axioms rows
#print axioms two_removed
#print axioms old_unit_offset_iff
#print axioms new_unit_offset_iff

end Wheel73
