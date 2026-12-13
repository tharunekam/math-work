import Mathlib

/-! Research-only arithmetic interfaces for the private parallel-pole decoder. -/
namespace Fleet661ParallelPoles

theorem closePair_norm_switch (x : ℤ) :
    (-(x+2)+(x+1))^2 + (-1+(1-x))^2 = x^2 + 1 := by ring

theorem closePair_diag_one (x : ℤ) :
    (2*x+1)^2+(x+2)^2 = 5*x^2+8*x+5 := by ring

theorem closePair_diag_two (x : ℤ) :
    (2*x+3)^2+(2-x)^2 = 5*x^2+8*x+13 := by ring

theorem closePair_diag_three (x : ℤ) :
    (2*x+1)^2+(x+4)^2 = 5*x^2+12*x+17 := by ring

theorem closePair_diag_four (x : ℤ) :
    (2*x+3)^2+x^2 = 5*x^2+12*x+9 := by ring

theorem closePair_resultant (x : ℤ) :
    32 = 16*(x^2+1) - (((x+2)^2+1)-(x^2+1))*(4*x-4) := by ring

theorem triangleDifference_norm13_impossible (a b c d : ℤ)
    (ha : a = -2 ∨ a = -1 ∨ a = 0 ∨ a = 1 ∨ a = 2)
    (hb : b = -1 ∨ b = 0 ∨ b = 1)
    (hc : c = -2 ∨ c = -1 ∨ c = 0 ∨ c = 1 ∨ c = 2)
    (hd : d = -1 ∨ d = 0 ∨ d = 1)
    (hab : a = -2 ∨ a = 2 → b = 0)
    (hcd : c = -2 ∨ c = 2 → d = 0) :
    (a-c)^2+(b-d)^2 ≠ 13 := by
  rcases ha with rfl | rfl | rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl | rfl | rfl <;>
    rcases hd with rfl | rfl | rfl <;>
    norm_num at *

theorem pairedEnergy_growth_certificate : (27 : ℚ)/15 = 9/5 := by norm_num

/-- The two opposite-color pins in a local close pair have an actual common radius. -/
theorem closePair_bilateral_pin (x : ℤ) :
    ((x+1-x)^2+(x+1-1)^2 = x^2+1) ∧
    ((x+1-(x+2))^2+(x+1-1)^2 = x^2+1) := by
  constructor <;> ring

/-! Exact finite certificate from b=3,T=0,S=2. Uncompiled at this checkpoint. -/
def parallelSeedA : Finset (ℤ × ℤ) :=
  {(0,0), (18,14), (5,15), (-1,17), (-14,18), (30,16), (17,17),
   (34,18), (15,21), (-3,29), (-16,30), (1,31), (-18,34)}

def parallelSeedB : Finset (ℤ × ℤ) :=
  {(7,6), (-6,7), (11,8), (-8,11), (23,10), (28,25), (22,27),
   (9,28), (-10,23), (8,37), (-5,38), (-11,40), (-24,41)}

def parallelSeedPalette : Finset ℤ :=
  (parallelSeedA.product parallelSeedB).image
    (fun p => (p.1.1-p.2.1)^2+(p.1.2-p.2.2)^2)

theorem parallelSeedA_card : parallelSeedA.card = 13 := by decide

theorem parallelSeedB_card : parallelSeedB.card = 13 := by decide

theorem parallelSeed_disjoint : Disjoint parallelSeedA parallelSeedB := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem parallelSeed_palette_card : parallelSeedPalette.card = 56 := by decide

end Fleet661ParallelPoles
