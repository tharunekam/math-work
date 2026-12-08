module
prelude
public import H2PartitionBounds
import all H2PartitionBounds
import all H3Bank
public section
namespace OMA.Erdos142P23.FourTermInterval.Portable23.PartitionBounds.Examples

theorem right14_0 {s : Nat → Bool} (free : Free s 90) (known : Known s 32676543224732) :
    count s 45 45 ≤ 14 := by
  have h := front_exclusions (k := 21) free known (by decide)
  have counted : count (forced 32676543224732) 45 21 = 21 := by decide +kernel
  have finalCap : Capped.bound capacities (45-21) = 14 := by decide +kernel
  rw [counted, finalCap] at h
  omega

theorem right14_1 {s : Nat → Bool} (free : Free s 90) (known : Known s 32644330970012) :
    count s 45 45 ≤ 14 := by
  have h := front_exclusions (k := 21) free known (by decide)
  have counted : count (forced 32644330970012) 45 21 = 21 := by decide +kernel
  have finalCap : Capped.bound capacities (45-21) = 14 := by decide +kernel
  rw [counted, finalCap] at h
  omega

theorem right14_2 {s : Nat → Bool} (free : Free s 90) (known : Known s 32608360618908) :
    count s 45 45 ≤ 14 := by
  have h := front_exclusions (k := 21) free known (by decide)
  have counted : count (forced 32608360618908) 45 21 = 21 := by decide +kernel
  have finalCap : Capped.bound capacities (45-21) = 14 := by decide +kernel
  rw [counted, finalCap] at h
  omega

theorem right14_3 {s : Nat → Bool} (free : Free s 90) (known : Known s 32644129643420) :
    count s 45 45 ≤ 14 := by
  have h := front_exclusions (k := 21) free known (by decide)
  have counted : count (forced 32644129643420) 45 21 = 21 := by decide +kernel
  have finalCap : Capped.bound capacities (45-21) = 14 := by decide +kernel
  rw [counted, finalCap] at h
  omega

theorem right14_4 {s : Nat → Bool} (free : Free s 90) (known : Known s 32607824010140) :
    count s 45 45 ≤ 14 := by
  have h := front_exclusions (k := 21) free known (by decide)
  have counted : count (forced 32607824010140) 45 21 = 21 := by decide +kernel
  have finalCap : Capped.bound capacities (45-21) = 14 := by decide +kernel
  rw [counted, finalCap] at h
  omega

theorem right14_5 {s : Nat → Bool} (free : Free s 90) (known : Known s 29498319842766) :
    count s 45 45 ≤ 14 := by
  have h := front_exclusions (k := 21) free known (by decide)
  have counted : count (forced 29498319842766) 45 21 = 21 := by decide +kernel
  have finalCap : Capped.bound capacities (45-21) = 14 := by decide +kernel
  rw [counted, finalCap] at h
  omega

theorem right14_6 {s : Nat → Bool} (free : Free s 90) (known : Known s 29482213715406) :
    count s 45 45 ≤ 14 := by
  have h := front_exclusions (k := 21) free known (by decide)
  have counted : count (forced 29482213715406) 45 21 = 21 := by decide +kernel
  have finalCap : Capped.bound capacities (45-21) = 14 := by decide +kernel
  rw [counted, finalCap] at h
  omega

theorem right14_7 {s : Nat → Bool} (free : Free s 90) (known : Known s 31293361884725) :
    count s 45 45 ≤ 14 := by
  have h := front_exclusions (k := 21) free known (by decide)
  have counted : count (forced 31293361884725) 45 21 = 21 := by decide +kernel
  have finalCap : Capped.bound capacities (45-21) = 14 := by decide +kernel
  rw [counted, finalCap] at h
  omega

theorem right14_8 {s : Nat → Bool} (free : Free s 90) (known : Known s 32555948082589) :
    count s 45 45 ≤ 14 := by
  have h := front_exclusions (k := 21) free known (by decide)
  have counted : count (forced 32555948082589) 45 21 = 21 := by decide +kernel
  have finalCap : Capped.bound capacities (45-21) = 14 := by decide +kernel
  rw [counted, finalCap] at h
  omega

theorem right14_9 {s : Nat → Bool} (free : Free s 90) (known : Known s 32676340829597) :
    count s 45 45 ≤ 14 := by
  have h := front_exclusions (k := 21) free known (by decide)
  have counted : count (forced 32676340829597) 45 21 = 21 := by decide +kernel
  have finalCap : Capped.bound capacities (45-21) = 14 := by decide +kernel
  rw [counted, finalCap] at h
  omega

theorem right14_10 {s : Nat → Bool} (free : Free s 90) (known : Known s 32556081745309) :
    count s 45 45 ≤ 14 := by
  have h := front_exclusions (k := 21) free known (by decide)
  have counted : count (forced 32556081745309) 45 21 = 21 := by decide +kernel
  have finalCap : Capped.bound capacities (45-21) = 14 := by decide +kernel
  rw [counted, finalCap] at h
  omega

theorem right14_11 {s : Nat → Bool} (free : Free s 90) (known : Known s 32676207136157) :
    count s 45 45 ≤ 14 := by
  have h := front_exclusions (k := 21) free known (by decide)
  have counted : count (forced 32676207136157) 45 21 = 21 := by decide +kernel
  have finalCap : Capped.bound capacities (45-21) = 14 := by decide +kernel
  rw [counted, finalCap] at h
  omega

theorem right14_12 {s : Nat → Bool} (free : Free s 90) (known : Known s 32555948051869) :
    count s 45 45 ≤ 14 := by
  have h := front_exclusions (k := 21) free known (by decide)
  have counted : count (forced 32555948051869) 45 21 = 21 := by decide +kernel
  have finalCap : Capped.bound capacities (45-21) = 14 := by decide +kernel
  rw [counted, finalCap] at h
  omega

theorem right14_13 {s : Nat → Bool} (free : Free s 90) (known : Known s 31774416045927) :
    count s 45 45 ≤ 14 := by
  have h := front_exclusions (k := 21) free known (by decide)
  have counted : count (forced 31774416045927) 45 21 = 21 := by decide +kernel
  have finalCap : Capped.bound capacities (45-21) = 14 := by decide +kernel
  rw [counted, finalCap] at h
  omega

theorem right14_14 {s : Nat → Bool} (free : Free s 90) (known : Known s 32676292857063) :
    count s 45 45 ≤ 14 := by
  have h := front_exclusions (k := 21) free known (by decide)
  have counted : count (forced 32676292857063) 45 21 = 21 := by decide +kernel
  have finalCap : Capped.bound capacities (45-21) = 14 := by decide +kernel
  rw [counted, finalCap] at h
  omega

theorem right14_15 {s : Nat → Bool} (free : Free s 90) (known : Known s 32556033772775) :
    count s 45 45 ≤ 14 := by
  have h := front_exclusions (k := 21) free known (by decide)
  have counted : count (forced 32556033772775) 45 21 = 21 := by decide +kernel
  have finalCap : Capped.bound capacities (45-21) = 14 := by decide +kernel
  rw [counted, finalCap] at h
  omega

theorem right14_16 {s : Nat → Bool} (free : Free s 90) (known : Known s 31224642407991) :
    count s 45 45 ≤ 14 := by
  have h := front_exclusions (k := 21) free known (by decide)
  have counted : count (forced 31224642407991) 45 21 = 21 := by decide +kernel
  have finalCap : Capped.bound capacities (45-21) = 14 := by decide +kernel
  rw [counted, finalCap] at h
  omega

theorem right14_17 {s : Nat → Bool} (free : Free s 90) (known : Known s 31155922931255) :
    count s 45 45 ≤ 14 := by
  have h := front_exclusions (k := 21) free known (by decide)
  have counted : count (forced 31155922931255) 45 21 = 21 := by decide +kernel
  have finalCap : Capped.bound capacities (45-21) = 14 := by decide +kernel
  rw [counted, finalCap] at h
  omega

end OMA.Erdos142P23.FourTermInterval.Portable23.PartitionBounds.Examples
set_option pp.width 1000
#print axioms OMA.Erdos142P23.FourTermInterval.Portable23.PartitionBounds.Examples.right14_0
#print axioms OMA.Erdos142P23.FourTermInterval.Portable23.PartitionBounds.Examples.right14_1
#print axioms OMA.Erdos142P23.FourTermInterval.Portable23.PartitionBounds.Examples.right14_2
#print axioms OMA.Erdos142P23.FourTermInterval.Portable23.PartitionBounds.Examples.right14_3
#print axioms OMA.Erdos142P23.FourTermInterval.Portable23.PartitionBounds.Examples.right14_4
#print axioms OMA.Erdos142P23.FourTermInterval.Portable23.PartitionBounds.Examples.right14_5
#print axioms OMA.Erdos142P23.FourTermInterval.Portable23.PartitionBounds.Examples.right14_6
#print axioms OMA.Erdos142P23.FourTermInterval.Portable23.PartitionBounds.Examples.right14_7
#print axioms OMA.Erdos142P23.FourTermInterval.Portable23.PartitionBounds.Examples.right14_8
#print axioms OMA.Erdos142P23.FourTermInterval.Portable23.PartitionBounds.Examples.right14_9
#print axioms OMA.Erdos142P23.FourTermInterval.Portable23.PartitionBounds.Examples.right14_10
#print axioms OMA.Erdos142P23.FourTermInterval.Portable23.PartitionBounds.Examples.right14_11
#print axioms OMA.Erdos142P23.FourTermInterval.Portable23.PartitionBounds.Examples.right14_12
#print axioms OMA.Erdos142P23.FourTermInterval.Portable23.PartitionBounds.Examples.right14_13
#print axioms OMA.Erdos142P23.FourTermInterval.Portable23.PartitionBounds.Examples.right14_14
#print axioms OMA.Erdos142P23.FourTermInterval.Portable23.PartitionBounds.Examples.right14_15
#print axioms OMA.Erdos142P23.FourTermInterval.Portable23.PartitionBounds.Examples.right14_16
#print axioms OMA.Erdos142P23.FourTermInterval.Portable23.PartitionBounds.Examples.right14_17
