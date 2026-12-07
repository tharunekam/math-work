import PackedFree
import PhysicalDecision
import Fibre21Scores

namespace Erdos142Interval90.FourteenPrefixes
open FourTermInterval FourTermInterval.Extrema FourTermInterval.AvailabilityCatalogue
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def prefixes : List Nat := [6003255,6003259,7033703,7220461,7452855,7461431,
  7562603,7576119,7744743,7744749,7744967,7769799]

def evens (s : Nat → Bool) (j : Nat) := s (2*j)
def prefix (s : Nat → Bool) := mask (evens s) 0 23

private theorem evens_free {s : Nat → Bool} (free : Free s 90) : Free (evens s) 45 := by
  intro a d positive room h₀ h₁ h₂ h₃
  apply free (2*a) (2*d) (by omega) (by omega) h₀
  · have eq : 2*a+2*d = 2*(a+d) := by omega
    rw [eq]
    exact h₁
  · have eq : 2*a+2*(2*d) = 2*(a+2*d) := by omega
    rw [eq]
    exact h₂
  · have eq : 2*a+3*(2*d) = 2*(a+3*d) := by omega
    rw [eq]
    exact h₃

private theorem catalogue :
    FourTermInterval.AvailabilityCatalogue.classify Fibre21.Checked.shortScore prefixes.contains Fibre21.Checked.Front.rows
      23 0 0 0 0 14 = true := by decide +kernel

theorem covered {s : Nat → Bool} (free : Free s 90) (size : count (evens s) 0 23 = 14) :
    prefix s ∈ prefixes := by
  have valid := evens_free free
  have result := FourTermInterval.AvailabilityCatalogue.complete Fibre21.Checked.Front.rows valid (Fibre21.Checked.short_valid _ valid)
    23 0 0 0 0 14 (by decide) (by simp) (by simp) size.symm catalogue
  exact List.contains_iff_mem.mp (by simpa only [prefix,Nat.pow_zero,Nat.one_mul,Nat.zero_add] using result)

/-- Place the set bits of a prefix at the corresponding even physical sites. -/
def spread (word : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => spread word n ||| (if word.testBit n then 2^(2*n) else 0)

theorem known_of_prefix {s : Nat → Bool} {key seed : Nat} (front : prefix s = key)
    (short : seed < 2^45) (mapping : ∀ j : Fin 45, seed.testBit j.val = true →
      j.val%2 = 0 ∧ key.testBit (j.val/2) = true) : PhysicalDecision.Known s seed := by
  intro i hit
  have inside : i < 45 := by
    apply Nat.lt_of_not_ge
    intro large
    have below := Nat.lt_of_lt_of_le short (Nat.pow_le_pow_right Nat.zero_lt_two large)
    exact Bool.noConfusion (hit.symm.trans (Nat.testBit_lt_two_pow below))
  obtain ⟨even, bit⟩ := mapping ⟨i,inside⟩ hit
  have exactSite : 2*(i/2) = i := by omega
  have actual := mask_testBit (evens s) 0 23 (i/2) (by omega)
  change (mask (evens s) 0 23).testBit (i/2) = s (2*(0+i/2)) at actual
  change mask (evens s) 0 23 = key at front
  rw [front, Nat.zero_add, exactSite] at actual
  exact ⟨by omega, actual.symm.trans bit⟩

def good (key : Nat) : Bool :=
  let board := spread key 23
  PackedFree.check 90 board && decide (count (evens board.testBit) 0 23 = 14 ∧ prefix board.testBit = key)

private theorem valid_list : prefixes.all good = true := by decide +kernel

theorem exact_prefixes (key : Nat) : key ∈ prefixes ↔
    ∃ s : Nat → Bool, Free s 90 ∧ count (evens s) 0 23 = 14 ∧ prefix s = key := by
  constructor
  · intro member
    have facts := List.all_eq_true.mp valid_list key member
    simp only [good, Bool.and_eq_true, decide_eq_true_eq] at facts
    exact ⟨(spread key 23).testBit, PackedFree.sound 90 _ facts.1, facts.2⟩
  · rintro ⟨s,free,size,rfl⟩
    exact covered free size

end Erdos142Interval90.FourteenPrefixes
