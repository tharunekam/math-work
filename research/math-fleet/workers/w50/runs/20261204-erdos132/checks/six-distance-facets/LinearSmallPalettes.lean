import SmallWordPolarization

namespace Erdos132.LinearSmallPalettes
open Erdos132.SmallWordPolarization (Measured grounded)
open Erdos132.RhombusPolarization (Plane)

set_option maxRecDepth 150000

/-- Grounded ratios for order 12, catalogue index 0. -/
theorem ratios12_0 (p : Fin 12 ↪ Plane) (v : Nat → ℝ)
    (observed : Measured 233142127951478089490660514652220349829877133058786077970944 p v) :
    v 0=3*v 1 ∧ v 2=9*v 1 ∧ v 3=12*v 1 ∧ v 4=4*v 1 ∧ v 5=7*v 1 := by
  have h0 := grounded observed 0 1 4 8 0 4 (by decide)
  change 0+v 0-v 1-v 1=v 1+v 1-0-v 1 at h0
  have h1 := grounded observed 0 1 7 11 0 7 (by decide)
  change 0+v 0-v 0-v 0=v 0+v 0-0-v 2 at h1
  have h2 := grounded observed 2 11 4 10 2 4 (by decide)
  change 0+v 3-v 4-v 4=v 4+v 4-0-v 4 at h2
  have h3 := grounded observed 0 1 4 8 0 3 (by decide)
  change 0+v 0-v 1-v 1=v 0+v 3-v 5-v 5 at h3
  have h4 := grounded observed 0 1 4 8 0 5 (by decide)
  change 0+v 0-v 1-v 1=v 1+v 4-v 0-v 1 at h4
  repeat' constructor <;> linarith only [h0,h1,h2,h3,h4]

/-- Grounded ratios for order 12, catalogue index 1. -/
theorem ratios12_1 (p : Fin 12 ↪ Plane) (v : Nat → ℝ)
    (observed : Measured 7068194434844100569218902785952596169886854756951398552064 p v) :
    v 0=3*v 1 ∧ v 2=9*v 1 ∧ v 3=12*v 1 ∧ v 4=4*v 1 ∧ v 5=7*v 1 := by
  have h0 := grounded observed 0 1 4 8 0 4 (by decide)
  change 0+v 0-v 1-v 1=v 1+v 1-0-v 1 at h0
  have h1 := grounded observed 0 2 3 7 0 3 (by decide)
  change 0+v 0-v 0-v 0=v 0+v 0-0-v 2 at h1
  have h2 := grounded observed 1 3 5 11 1 5 (by decide)
  change 0+v 3-v 4-v 4=v 4+v 4-0-v 4 at h2
  have h3 := grounded observed 0 1 4 8 0 3 (by decide)
  change 0+v 0-v 1-v 1=v 0+v 3-v 5-v 5 at h3
  have h4 := grounded observed 0 1 4 8 0 5 (by decide)
  change 0+v 0-v 1-v 1=v 1+v 4-v 0-v 1 at h4
  repeat' constructor <;> linarith only [h0,h1,h2,h3,h4]

/-- Grounded ratios for order 12, catalogue index 2. -/
theorem ratios12_2 (p : Fin 12 ↪ Plane) (v : Nat → ℝ)
    (observed : Measured 114893403970060131550735057475738126313306098677624292835392 p v) :
    v 0=7*v 3 ∧ v 1=9*v 3 ∧ v 2=3*v 3 ∧ v 4=4*v 3 ∧ v 5=12*v 3 := by
  have h0 := grounded observed 0 3 6 7 0 6 (by decide)
  change 0+v 1-v 2-v 2=v 2+v 2-0-v 2 at h0
  have h1 := grounded observed 0 6 8 10 0 8 (by decide)
  change 0+v 2-v 3-v 3=v 3+v 3-0-v 3 at h1
  have h2 := grounded observed 1 2 3 8 1 3 (by decide)
  change 0+v 5-v 4-v 4=v 4+v 4-0-v 4 at h2
  have h3 := grounded observed 0 3 6 7 1 4 (by decide)
  change v 0+v 4-v 3-v 0=v 0+v 3-v 3-v 4 at h3
  have h4 := grounded observed 0 3 6 7 1 6 (by decide)
  change v 0+v 4-v 3-v 0=v 2+v 2-0-v 2 at h4
  repeat' constructor <;> linarith only [h0,h1,h2,h3,h4]

/-- Grounded ratios for order 12, catalogue index 3. -/
theorem ratios12_3 (p : Fin 12 ↪ Plane) (v : Nat → ℝ)
    (observed : Measured 277524495290387140819780236411372617278132249225718318043200 p v) :
    v 0=13*v 5 ∧ v 1=4*v 5 ∧ v 2=9*v 5 ∧ v 3=7*v 5 ∧ v 4=3*v 5 := by
  have h0 := grounded observed 0 6 8 10 0 8 (by decide)
  change 0+v 2-v 4-v 4=v 4+v 4-0-v 4 at h0
  have h1 := grounded observed 3 9 7 8 3 7 (by decide)
  change 0+v 4-v 5-v 5=v 5+v 5-0-v 5 at h1
  have h2 := grounded observed 0 6 8 10 1 2 (by decide)
  change v 0+v 3-v 1-v 0=v 0+v 5-v 3-v 1 at h2
  have h3 := grounded observed 0 6 8 10 1 3 (by decide)
  change v 0+v 3-v 1-v 0=v 1+v 3-v 5-v 3 at h3
  have h4 := grounded observed 0 6 8 10 1 8 (by decide)
  change v 0+v 3-v 1-v 0=v 4+v 4-0-v 4 at h4
  repeat' constructor <;> linarith only [h0,h1,h2,h3,h4]

/-- Grounded ratios for order 12, catalogue index 4. -/
theorem ratios12_4 (p : Fin 12 ↪ Plane) (v : Nat → ℝ)
    (observed : Measured 57304992257372798741535010890275880467803092099629224632896 p v) :
    v 0=3*v 1 ∧ v 2=4*v 1 ∧ v 3=7*v 1 ∧ v 4=9*v 1 := by
  have h0 := grounded observed 0 1 3 10 0 3 (by decide)
  change 0+v 0-v 1-v 1=v 1+v 1-0-v 1 at h0
  have h1 := grounded observed 0 9 1 2 0 1 (by decide)
  change 0+v 0-v 0-v 0=v 0+v 0-0-v 4 at h1
  have h2 := grounded observed 0 1 3 10 0 5 (by decide)
  change 0+v 0-v 1-v 1=v 2+v 3-v 3-v 0 at h2
  have h3 := grounded observed 0 1 3 10 2 8 (by decide)
  change v 0+v 4-v 3-v 2=v 3+v 3-v 4-v 2 at h3
  repeat' constructor <;> linarith only [h0,h1,h2,h3]

/-- Grounded ratios for order 12, catalogue index 5. -/
theorem ratios12_5 (p : Fin 12 ↪ Plane) (v : Nat → ℝ)
    (observed : Measured 266314448005513110632409581122966888934910525862995701867072 p v) :
    v 0=9*v 2 ∧ v 1=13*v 2 ∧ v 3=3*v 2 ∧ v 4=7*v 2 ∧ v 5=4*v 2 := by
  have h0 := grounded observed 0 7 5 6 0 5 (by decide)
  change 0+v 3-v 2-v 2=v 2+v 2-0-v 2 at h0
  have h1 := grounded observed 3 5 9 10 3 9 (by decide)
  change 0+v 0-v 3-v 3=v 3+v 3-0-v 3 at h1
  have h2 := grounded observed 0 7 5 6 0 10 (by decide)
  change 0+v 3-v 2-v 2=v 5+v 2-v 3-v 2 at h2
  have h3 := grounded observed 0 7 5 6 5 8 (by decide)
  change v 2+v 2-0-v 2=v 4+v 2-v 5-v 3 at h3
  have h4 := grounded observed 1 8 3 10 0 2 (by decide)
  change v 0+v 4-v 1-v 5=v 0+v 5-v 4-v 4 at h4
  repeat' constructor <;> linarith only [h0,h1,h2,h3,h4]

/-- Grounded ratios for order 12, catalogue index 6. -/
theorem ratios12_6 (p : Fin 12 ↪ Plane) (v : Nat → ℝ)
    (observed : Measured 32432525330633787209150025273311397168372851567981413343808 p v) :
    v 0=13*v 3 ∧ v 1=3*v 3 ∧ v 2=7*v 3 ∧ v 4=9*v 3 ∧ v 5=4*v 3 := by
  have h0 := grounded observed 0 8 3 4 0 3 (by decide)
  change 0+v 4-v 1-v 1=v 1+v 1-0-v 1 at h0
  have h1 := grounded observed 1 9 6 8 1 6 (by decide)
  change 0+v 1-v 3-v 3=v 3+v 3-0-v 3 at h1
  have h2 := grounded observed 0 8 3 4 1 5 (by decide)
  change v 0+v 3-v 2-v 5=v 2+v 3-v 3-v 5 at h2
  have h3 := grounded observed 0 8 3 4 3 5 (by decide)
  change v 1+v 1-0-v 1=v 2+v 3-v 3-v 5 at h3
  have h4 := grounded observed 0 8 3 4 3 7 (by decide)
  change v 1+v 1-0-v 1=v 3+v 5-v 3-v 3 at h4
  repeat' constructor <;> linarith only [h0,h1,h2,h3,h4]

/-- Grounded ratios for order 12, catalogue index 7. -/
theorem ratios12_7 (p : Fin 12 ↪ Plane) (v : Nat → ℝ)
    (observed : Measured 183082967120214000976453018423619683574691539685078001852992 p v) :
    v 0=13*v 3 ∧ v 1=3*v 3 ∧ v 2=7*v 3 ∧ v 4=9*v 3 ∧ v 5=4*v 3 := by
  have h0 := grounded observed 0 8 3 4 0 3 (by decide)
  change 0+v 4-v 1-v 1=v 1+v 1-0-v 1 at h0
  have h1 := grounded observed 1 9 6 8 1 6 (by decide)
  change 0+v 1-v 3-v 3=v 3+v 3-0-v 3 at h1
  have h2 := grounded observed 0 8 3 4 1 5 (by decide)
  change v 0+v 3-v 2-v 5=v 2+v 3-v 3-v 5 at h2
  have h3 := grounded observed 0 8 3 4 3 5 (by decide)
  change v 1+v 1-0-v 1=v 2+v 3-v 3-v 5 at h3
  have h4 := grounded observed 0 8 3 4 3 7 (by decide)
  change v 1+v 1-0-v 1=v 3+v 5-v 3-v 3 at h4
  repeat' constructor <;> linarith only [h0,h1,h2,h3,h4]

/-- Grounded ratios for order 12, catalogue index 8. -/
theorem ratios12_8 (p : Fin 12 ↪ Plane) (v : Nat → ℝ)
    (observed : Measured 28486278694088444732495722988162509444086336250936176779840 p v) :
    v 0=3*v 4 ∧ v 1=2*v 4 ∧ v 2+v 3=4*v 4 ∧ v 5=4*v 4 := by
  have h0 := grounded observed 0 2 9 11 0 9 (by decide)
  change 0+v 0-v 4-v 4=v 4+v 4-0-v 4 at h0
  have h1 := grounded observed 0 2 9 11 3 9 (by decide)
  change v 1+v 2-v 4-v 2=v 4+v 4-0-v 4 at h1
  have h2 := grounded observed 0 10 3 4 0 3 (by decide)
  change 0+v 5-v 1-v 1=v 1+v 1-0-v 5 at h2
  have h3 := grounded observed 0 2 9 11 3 5 (by decide)
  change v 1+v 2-v 4-v 2=v 2+v 3-v 4-v 1 at h3
  repeat' constructor <;> linarith only [h0,h1,h2,h3]

/-- Grounded ratios for order 12, catalogue index 9. -/
theorem ratios12_9 (p : Fin 12 ↪ Plane) (v : Nat → ℝ)
    (observed : Measured 269960776705672110622190099634727415671375380426794222854720 p v) :
    v 0=v 4-v 3 ∧ v 1=v 5+2*v 3 ∧ v 2=3*v 3 := by
  have h0 := grounded observed 0 5 6 7 0 6 (by decide)
  change 0+v 2-v 3-v 3=v 3+v 3-0-v 3 at h0
  have h1 := grounded observed 0 5 6 7 6 8 (by decide)
  change v 3+v 3-0-v 3=v 4+v 5-v 0-v 5 at h1
  have h2 := grounded observed 0 5 6 7 1 8 (by decide)
  change v 0+v 1-v 5-v 4=v 4+v 5-v 0-v 5 at h2
  repeat' constructor <;> linarith only [h0,h1,h2]

/-- Grounded ratios for order 12, catalogue index 10. -/
theorem ratios12_10 (p : Fin 12 ↪ Plane) (v : Nat → ℝ)
    (observed : Measured 57626919300220108000898753954447739932747512879551269876800 p v) :
    v 0=9*v 3 ∧ v 1=4*v 3 ∧ v 2=7*v 3 ∧ v 4=3*v 3 ∧ v 5=13*v 3 := by
  have h0 := grounded observed 0 9 5 7 0 5 (by decide)
  change 0+v 4-v 3-v 3=v 3+v 3-0-v 3 at h0
  have h1 := grounded observed 3 4 5 11 3 5 (by decide)
  change 0+v 4-v 4-v 4=v 4+v 4-0-v 0 at h1
  have h2 := grounded observed 0 9 5 7 0 3 (by decide)
  change 0+v 4-v 3-v 3=v 1+v 3-v 4-v 3 at h2
  have h3 := grounded observed 0 9 5 7 3 4 (by decide)
  change v 1+v 3-v 4-v 3=v 2+v 3-v 4-v 1 at h3
  have h4 := grounded observed 2 3 8 10 0 1 (by decide)
  change v 0+v 1-v 2-v 2=v 0+v 2-v 1-v 5 at h4
  repeat' constructor <;> linarith only [h0,h1,h2,h3,h4]

/-- Grounded ratios for order 12, catalogue index 11. -/
theorem ratios12_11 (p : Fin 12 ↪ Plane) (v : Nat → ℝ)
    (observed : Measured 19826664539070131752631250265851777658896968589287822799936 p v) :
    v 0=3*v 1 ∧ v 2=7*v 1 ∧ v 3=4*v 1 ∧ v 4=9*v 1 ∧ v 5=13*v 1 := by
  have h0 := grounded observed 0 1 3 10 0 3 (by decide)
  change 0+v 0-v 1-v 1=v 1+v 1-0-v 1 at h0
  have h1 := grounded observed 0 9 1 2 0 1 (by decide)
  change 0+v 0-v 0-v 0=v 0+v 0-0-v 4 at h1
  have h2 := grounded observed 0 1 3 10 0 4 (by decide)
  change 0+v 0-v 1-v 1=v 2+v 3-v 2-v 0 at h2
  have h3 := grounded observed 0 1 3 10 2 6 (by decide)
  change v 0+v 4-v 2-v 3=v 2+v 2-v 4-v 3 at h3
  have h4 := grounded observed 0 9 1 2 3 11 (by decide)
  change v 1+v 3-v 1-v 2=v 2+v 3-v 1-v 5 at h4
  repeat' constructor <;> linarith only [h0,h1,h2,h3,h4]

/-- Grounded ratios for order 12, catalogue index 13. -/
theorem ratios12_13 (p : Fin 12 ↪ Plane) (v : Nat → ℝ)
    (observed : Measured 254623015858083744418587238998769092747720082412810695189576 p v) :
    v 0=2*v 2 ∧ v 1=v 4+v 5-v 3 := by
  have h0 := grounded observed 0 1 4 5 0 4 (by decide)
  change 0+v 0-v 2-v 2=v 2+v 2-0-v 0 at h0
  have h1 := grounded observed 0 1 4 5 2 8 (by decide)
  change v 1+v 3-v 5-v 4=v 4+v 5-v 1-v 3 at h1
  repeat' constructor <;> linarith only [h0,h1]

/-- Grounded ratios for order 13, catalogue index 0. -/
theorem ratios13_0 (p : Fin 13 ↪ Plane) (v : Nat → ℝ)
    (observed : Measured 17481104983584574186827277564333198864240189772488210277942544553742848 p v) :
    v 0=3*v 1 ∧ v 2=9*v 1 ∧ v 3=12*v 1 ∧ v 4=4*v 1 ∧ v 5=7*v 1 := by
  have h0 := grounded observed 0 1 4 8 0 4 (by decide)
  change 0+v 0-v 1-v 1=v 1+v 1-0-v 1 at h0
  have h1 := grounded observed 0 1 7 11 0 7 (by decide)
  change 0+v 0-v 0-v 0=v 0+v 0-0-v 2 at h1
  have h2 := grounded observed 1 3 5 12 1 5 (by decide)
  change 0+v 3-v 4-v 4=v 4+v 4-0-v 4 at h2
  have h3 := grounded observed 0 1 4 8 0 3 (by decide)
  change 0+v 0-v 1-v 1=v 0+v 3-v 5-v 5 at h3
  have h4 := grounded observed 0 1 4 8 0 5 (by decide)
  change 0+v 0-v 1-v 1=v 1+v 4-v 0-v 1 at h4
  repeat' constructor <;> linarith only [h0,h1,h2,h3,h4]

/-- Grounded ratios for order 13, catalogue index 1. -/
theorem ratios13_1 (p : Fin 13 ↪ Plane) (v : Nat → ℝ)
    (observed : Measured 30768374290079373291504606938789421191324857571732865452409839526464 p v) :
    v 0=3*v 4 ∧ v 1=2*v 4 ∧ v 2+v 3=4*v 4 ∧ v 5=4*v 4 := by
  have h0 := grounded observed 0 1 9 12 0 9 (by decide)
  change 0+v 0-v 4-v 4=v 4+v 4-0-v 4 at h0
  have h1 := grounded observed 0 1 9 12 3 9 (by decide)
  change v 1+v 3-v 4-v 3=v 4+v 4-0-v 4 at h1
  have h2 := grounded observed 0 10 3 4 0 3 (by decide)
  change 0+v 5-v 1-v 1=v 1+v 1-0-v 5 at h2
  have h3 := grounded observed 0 1 9 12 3 6 (by decide)
  change v 1+v 3-v 4-v 3=v 3+v 2-v 4-v 1 at h3
  repeat' constructor <;> linarith only [h0,h1,h2,h3]

end Erdos132.LinearSmallPalettes

#print axioms Erdos132.LinearSmallPalettes.ratios12_0
#print axioms Erdos132.LinearSmallPalettes.ratios12_1
#print axioms Erdos132.LinearSmallPalettes.ratios12_2
#print axioms Erdos132.LinearSmallPalettes.ratios12_3
#print axioms Erdos132.LinearSmallPalettes.ratios12_4
#print axioms Erdos132.LinearSmallPalettes.ratios12_5
#print axioms Erdos132.LinearSmallPalettes.ratios12_6
#print axioms Erdos132.LinearSmallPalettes.ratios12_7
#print axioms Erdos132.LinearSmallPalettes.ratios12_8
#print axioms Erdos132.LinearSmallPalettes.ratios12_9
#print axioms Erdos132.LinearSmallPalettes.ratios12_10
#print axioms Erdos132.LinearSmallPalettes.ratios12_11
#print axioms Erdos132.LinearSmallPalettes.ratios12_13
#print axioms Erdos132.LinearSmallPalettes.ratios13_0
#print axioms Erdos132.LinearSmallPalettes.ratios13_1
