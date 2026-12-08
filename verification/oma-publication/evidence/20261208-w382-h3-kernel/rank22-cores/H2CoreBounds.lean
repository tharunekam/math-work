module
prelude
public import H3BitmaskDual
import all H3BitmaskDual
import all H3Bank
public section
namespace OMA.Erdos142P23.FourTermInterval.Portable23.CoreBounds
open OMA.Erdos142P23.FourTermInterval.AffineCover

/-- A certificate using only known occupied sites in the left half bounds the
unchanged right half for every progression-free board containing those sites. -/
theorem right_of_verified_cover {word weight goal : Nat} {proof : Certificate}
    (size : count word.testBit 0 45 = weight)
    (valid : bitCheck 90 (weight + goal) bank proof (sites word true) (sites word false) = true)
    {s : Nat → Bool} (free : Free s 90) (known : Known s word) : count s 45 45 ≤ goal := by
  let cut := trim s word
  have cutFree : Free cut 90 := trim_free free known
  have checked : check 90 (weight+goal) bank proof (sites word true) (sites word false) = true :=
    (bitCheck_eq 90 (weight+goal) bank proof (sites word true) (sites word false)).symm.trans valid
  have total : count cut 0 90 ≤ weight+goal :=
    sound bank_sound cutFree proof (sites word true) (sites word false)
      (fun _ member => at_site member) (fun _ member => at_site member) checked
  have left : count cut 0 45 = count word.testBit 0 45 :=
    count_agrees _ _ _ _ (fun j _ fits => by simp only [cut, trim, if_pos (show j < 45 by omega)])
  have right : count cut 45 45 = count s 45 45 :=
    count_agrees _ _ _ _ (fun j ge _ => by simp only [cut, trim, if_neg (show ¬j < 45 by omega)])
  have halves : count cut 0 90 = count cut 0 45 + count cut 45 45 := count_append cut 0 45 45
  rw [left, size, right] at halves
  omega
end OMA.Erdos142P23.FourTermInterval.Portable23.CoreBounds
set_option pp.width 1000
#print axioms OMA.Erdos142P23.FourTermInterval.Portable23.CoreBounds.right_of_verified_cover
