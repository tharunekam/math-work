import EightSiteBound

namespace Erdos142Interval90.EightSite
open FourTermInterval FourTermInterval.Extrema Erdos142Interval90.PhysicalDecision

def sites : List Nat := [11,35,36,39,40,42,43,44]
def mandatory : Nat := 32538672236544

private theorem decode : ∀ j : Fin 90, mandatory.testBit j.val = true → j.val ∈ sites := by decide +kernel

theorem sharp_upper {s : Nat → Bool} (free : Free s 90)
    (contains : ∀ j ∈ sites, s j = true) : count s 45 45 ≤ 19 := by
  have held : Known s mandatory := by
    intro j hit
    have inside : j < 90 := by
      apply Nat.lt_of_not_ge
      intro high
      have bound := Nat.lt_of_lt_of_le (show mandatory < 2^90 by decide)
        (Nat.pow_le_pow_right Nat.zero_lt_two high)
      exact Bool.noConfusion (hit.symm.trans (Nat.testBit_lt_two_pow bound))
    exact ⟨inside, contains j (decode ⟨j,inside⟩ hit)⟩
  exact entire_seed s free held (by simp)

theorem attained : ∃ s : Nat → Bool, Free s 90 ∧ (∀ i ∈ sites, s i = true) ∧ count s 45 45 = 19 := by
  let w : Nat := 1145495541232620929284048896
  refine ⟨w.testBit, PackedFree.sound 90 w (by decide +kernel), ?_, by decide +kernel⟩
  intro i mem
  have all : sites.all w.testBit = true := by decide +kernel
  exact List.all_eq_true.mp all i mem

def deletionWord : Nat → Nat
  | 11 => 574865614934572034368208896
  | 35 => 1000104907809581881639307264
  | 36 => 1068127120063425106717706240
  | 39 => 1067260905213952426191620096
  | 40 => 674285231226729817006147584
  | 42 => 530926277533029498754172928
  | 43 => 507251523365241209487362048
  | 44 => 1145495541232884812074715136
  | _ => 0

def deletionOK (i : Nat) : Bool :=
  let w := deletionWord i
  PackedFree.check 90 w && decide (count w.testBit 45 45 = 20 ∧ w.testBit i = false) &&
    sites.all (fun j => decide (j = i ∨ w.testBit j = true))

private theorem checked_deletions : sites.all deletionOK = true := by decide +kernel

theorem every_site_needed (i : Nat) (hi : i ∈ sites) :
    ∃ s : Nat → Bool, Free s 90 ∧ count s 45 45 = 20 ∧ s i = false ∧
      ∀ j ∈ sites, j ≠ i → s j = true := by
  have ok := List.all_eq_true.mp checked_deletions i hi
  simp only [deletionOK,Bool.and_eq_true,decide_eq_true_eq] at ok
  refine ⟨(deletionWord i).testBit, PackedFree.sound 90 _ ok.1.1, ok.1.2.1, ok.1.2.2, ?_⟩
  intro j mem different
  exact (of_decide_eq_true (List.all_eq_true.mp ok.2 j mem)).resolve_left different

#print axioms sharp_upper
#print axioms attained
#print axioms every_site_needed
end Erdos142Interval90.EightSite
