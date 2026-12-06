import Extrema
import PhysicalCapsGenuine
import PhysicalCaps31804531573431
import PhysicalCaps32608170874599
import PhysicalCaps16293641531523
import PhysicalCaps25089734553731
import PhysicalCaps29487781064835
import PhysicalCaps31651149361283
import PhysicalCaps31686804320387
import PhysicalCaps31719852060803
namespace Erdos142Interval90.PhysicalCaps
open FourTermInterval

open FourTermInterval.Extrema
theorem bound31804531573431 {s : Nat → Bool} (free : Free s 90)
    (fixed : mask s 0 45 = 31804531573431) : count s 45 45 ≤ 16 := by
  apply physical31804531573431 free (smallCaps free)
  intro i inside on
  have bit := mask_testBit s 0 45 i inside
  rw [fixed, Nat.zero_add] at bit
  exact bit.symm.trans on

theorem bound32608170874599 {s : Nat → Bool} (free : Free s 90)
    (fixed : mask s 0 45 = 32608170874599) : count s 45 45 ≤ 16 := by
  apply physical32608170874599 free (smallCaps free)
  intro i inside on
  have bit := mask_testBit s 0 45 i inside
  rw [fixed, Nat.zero_add] at bit
  exact bit.symm.trans on

theorem bound16293641531523 {s : Nat → Bool} (free : Free s 90)
    (fixed : mask s 0 45 = 16293641531523) : count s 45 45 ≤ 19 := by
  apply physical16293641531523 free (smallCaps free)
  intro i inside on
  have bit := mask_testBit s 0 45 i inside
  rw [fixed, Nat.zero_add] at bit
  exact bit.symm.trans on

theorem bound25089734553731 {s : Nat → Bool} (free : Free s 90)
    (fixed : mask s 0 45 = 25089734553731) : count s 45 45 ≤ 19 := by
  apply physical25089734553731 free (smallCaps free)
  intro i inside on
  have bit := mask_testBit s 0 45 i inside
  rw [fixed, Nat.zero_add] at bit
  exact bit.symm.trans on

theorem bound29487781064835 {s : Nat → Bool} (free : Free s 90)
    (fixed : mask s 0 45 = 29487781064835) : count s 45 45 ≤ 19 := by
  apply physical29487781064835 free (smallCaps free)
  intro i inside on
  have bit := mask_testBit s 0 45 i inside
  rw [fixed, Nat.zero_add] at bit
  exact bit.symm.trans on

theorem bound31651149361283 {s : Nat → Bool} (free : Free s 90)
    (fixed : mask s 0 45 = 31651149361283) : count s 45 45 ≤ 19 := by
  apply physical31651149361283 free (smallCaps free)
  intro i inside on
  have bit := mask_testBit s 0 45 i inside
  rw [fixed, Nat.zero_add] at bit
  exact bit.symm.trans on

theorem bound31686804320387 {s : Nat → Bool} (free : Free s 90)
    (fixed : mask s 0 45 = 31686804320387) : count s 45 45 ≤ 19 := by
  apply physical31686804320387 free (smallCaps free)
  intro i inside on
  have bit := mask_testBit s 0 45 i inside
  rw [fixed, Nat.zero_add] at bit
  exact bit.symm.trans on

theorem bound31719852060803 {s : Nat → Bool} (free : Free s 90)
    (fixed : mask s 0 45 = 31719852060803) : count s 45 45 ≤ 19 := by
  apply physical31719852060803 free (smallCaps free)
  intro i inside on
  have bit := mask_testBit s 0 45 i inside
  rw [fixed, Nat.zero_add] at bit
  exact bit.symm.trans on

end Erdos142Interval90.PhysicalCaps
