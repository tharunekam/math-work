import SevenDistanceRules

/-! Finite ordinary-kernel evaluations for each possible first positive distance. -/
namespace Green17SevenDistances
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem branch_1 : first 1=true := by decide +kernel
theorem branch_2 : first 2=true := by decide +kernel
theorem branch_3 : first 3=true := by decide +kernel
theorem branch_4 : first 4=true := by decide +kernel
theorem branch_5 : first 5=true := by decide +kernel
theorem branch_6 : first 6=true := by decide +kernel
theorem branch_7 : first 7=true := by decide +kernel
theorem branch_8 : first 8=true := by decide +kernel
theorem branch_9 : first 9=true := by decide +kernel
theorem branch_10 : first 10=true := by decide +kernel
theorem branch_11 : first 11=true := by decide +kernel
theorem branch_12 : first 12=true := by decide +kernel
theorem branch_13 : first 13=true := by decide +kernel
theorem branch_14 : first 14=true := by decide +kernel
theorem branch_15 : first 15=true := by decide +kernel
theorem branch_16 : first 16=true := by decide +kernel
theorem branch_17 : first 17=true := by decide +kernel
theorem branch_18 : first 18=true := by decide +kernel
theorem branch_19 : first 19=true := by decide +kernel
theorem branch_20 : first 20=true := by decide +kernel
theorem branch_21 : first 21=true := by decide +kernel
theorem branch_22 : first 22=true := by decide +kernel
theorem branch_23 : first 23=true := by decide +kernel
theorem branch_24 : first 24=true := by decide +kernel
theorem branch_25 : first 25=true := by decide +kernel
theorem branch_26 : first 26=true := by decide +kernel
theorem branch_27 : first 27=true := by decide +kernel
theorem branch_28 : first 28=true := by decide +kernel
theorem branch_29 : first 29=true := by decide +kernel
theorem branch_30 : first 30=true := by decide +kernel
theorem branch_31 : first 31=true := by decide +kernel
theorem branch_32 : first 32=true := by decide +kernel
theorem branch_33 : first 33=true := by decide +kernel
theorem branch_34 : first 34=true := by decide +kernel
theorem branch_35 : first 35=true := by decide +kernel
theorem branch_36 : first 36=true := by decide +kernel
theorem branch_37 : first 37=true := by decide +kernel
theorem branch_38 : first 38=true := by decide +kernel
theorem branch_39 : first 39=true := by decide +kernel
theorem branch_40 : first 40=true := by decide +kernel
theorem branch_41 : first 41=true := by decide +kernel
theorem branch_42 : first 42=true := by decide +kernel
theorem branch_43 : first 43=true := by decide +kernel
theorem branch_44 : first 44=true := by decide +kernel
theorem branch_45 : first 45=true := by decide +kernel
theorem branch_46 : first 46=true := by decide +kernel
theorem branch_47 : first 47=true := by decide +kernel
theorem branch_48 : first 48=true := by decide +kernel
theorem branch_49 : first 49=true := by decide +kernel
theorem branch_50 : first 50=true := by decide +kernel
theorem branch_51 : first 51=true := by decide +kernel
theorem every_first (a : Nat) (lo : 0<a) (hi : a≤51) : first a=true := by
  have domain : a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 ∨ a=9 ∨ a=10 ∨ a=11 ∨ a=12 ∨ a=13 ∨ a=14 ∨ a=15 ∨ a=16 ∨ a=17 ∨ a=18 ∨ a=19 ∨ a=20 ∨ a=21 ∨ a=22 ∨ a=23 ∨ a=24 ∨ a=25 ∨ a=26 ∨ a=27 ∨ a=28 ∨ a=29 ∨ a=30 ∨ a=31 ∨ a=32 ∨ a=33 ∨ a=34 ∨ a=35 ∨ a=36 ∨ a=37 ∨ a=38 ∨ a=39 ∨ a=40 ∨ a=41 ∨ a=42 ∨ a=43 ∨ a=44 ∨ a=45 ∨ a=46 ∨ a=47 ∨ a=48 ∨ a=49 ∨ a=50 ∨ a=51 := by omega
  rcases domain with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst a
  · exact branch_1
  · exact branch_2
  · exact branch_3
  · exact branch_4
  · exact branch_5
  · exact branch_6
  · exact branch_7
  · exact branch_8
  · exact branch_9
  · exact branch_10
  · exact branch_11
  · exact branch_12
  · exact branch_13
  · exact branch_14
  · exact branch_15
  · exact branch_16
  · exact branch_17
  · exact branch_18
  · exact branch_19
  · exact branch_20
  · exact branch_21
  · exact branch_22
  · exact branch_23
  · exact branch_24
  · exact branch_25
  · exact branch_26
  · exact branch_27
  · exact branch_28
  · exact branch_29
  · exact branch_30
  · exact branch_31
  · exact branch_32
  · exact branch_33
  · exact branch_34
  · exact branch_35
  · exact branch_36
  · exact branch_37
  · exact branch_38
  · exact branch_39
  · exact branch_40
  · exact branch_41
  · exact branch_42
  · exact branch_43
  · exact branch_44
  · exact branch_45
  · exact branch_46
  · exact branch_47
  · exact branch_48
  · exact branch_49
  · exact branch_50
  · exact branch_51

#print axioms every_first
end Green17SevenDistances
