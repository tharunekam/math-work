import PackedWitness
namespace MathFleet.W104.ReciprocalOddFold
open OMA.S_oeis_a401119 MathFleet.W104.PackedWitness MathFleet.W23.A401119
set_option maxRecDepth 50000
set_option maxHeartbeats 100000000

def invAt (pairs : List (Nat × Nat)) (x : Nat) : Nat :=
  ((pairs.find? (fun p => p.1 == x)).map Prod.snd).getD 0

theorem model42 : packedPow 42 8207801649081 2 43 (2^42) = 2 := by decide +kernel
theorem model46 : packedPow 46 120789156329401 2 47 (2^46) = 2 := by decide +kernel

def points_r21_a2_b17 : List Nat := [461685390222, 461685390223, 1118719740968, 1118719740969, 521837250485, 521837250484]
def inverse_r21_a2_b17 : Nat → Nat := invAt [(1,1),(77334281274,1550585852164),(77334281275,90498746538),(1576361228198,1184529),(1576361228199,1572066326210),(1636500507548,1118821941120),(1636500507549,521731148871)]
theorem witness_r21_a2_b17 : 6 ≤ diffUnif 42 8519681 := by
  have h : points_r21_a2_b17.toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 42 8207801649081 42 8519681 1 points_r21_a2_b17 inverse_r21_a2_b17
    (by decide) (by decide) model42 (by decide +kernel)
#print axioms witness_r21_a2_b17

def points_r21_a5_b14 : List Nat := [461685390222, 461685390223, 1118719740968, 1118719740969, 521837250485, 521837250484]
def inverse_r21_a5_b14 : Nat → Nat := invAt [(1,1),(77334281274,1550585852164),(77334281275,90498746538),(1576361228198,1184529),(1576361228199,1572066326210),(1636500507548,1118821941120),(1636500507549,521731148871)]
theorem witness_r21_a5_b14 : 6 ≤ diffUnif 42 34359738401 := by
  have h : points_r21_a5_b14.toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 42 8207801649081 42 34359738401 1 points_r21_a5_b14 inverse_r21_a5_b14
    (by decide) (by decide) model42 (by decide +kernel)
#print axioms witness_r21_a5_b14

def points_r21_a8_b11 : List Nat := [461685390222, 461685390223, 1118719740968, 1118719740969, 521837250485, 521837250484]
def inverse_r21_a8_b11 : Nat → Nat := invAt [(1,1),(77334281274,1550585852164),(77334281275,90498746538),(1576361228198,1184529),(1576361228199,1572066326210),(1636500507548,1118821941120),(1636500507549,521731148871)]
theorem witness_r21_a8_b11 : 6 ≤ diffUnif 42 536872961 := by
  have h : points_r21_a8_b11.toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 42 8207801649081 42 536872961 1 points_r21_a8_b11 inverse_r21_a8_b11
    (by decide) (by decide) model42 (by decide +kernel)
#print axioms witness_r21_a8_b11

def points_r23_a4_b5 : List Nat := [19952168254529, 19952168254528, 23394806015421, 23394806015420, 7097326431389, 7097326431388]
def inverse_r23_a4_b5 : Nat → Nat := invAt [(1,1),(8119618673148,21107259775405),(8119618673149,22339950343989),(21111886891296,8177922883886),(21111886891297,23454924682595),(22338132791516,23270454856278),(22338132791517,7737358716299)]
theorem witness_r23_a4_b5 : 6 ≤ diffUnif 46 134217761 := by
  have h : points_r23_a4_b5.toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 46 120789156329401 46 134217761 1 points_r23_a4_b5 inverse_r23_a4_b5
    (by decide) (by decide) model46 (by decide +kernel)
#print axioms witness_r23_a4_b5

def points_r23_a7_b13 : List Nat := [19952168254529, 19952168254528, 23394806015421, 23394806015420, 7097326431389, 7097326431388]
def inverse_r23_a7_b13 : Nat → Nat := invAt [(1,1),(8119618673148,21107259775405),(8119618673149,22339950343989),(21111886891296,8177922883886),(21111886891297,23454924682595),(22338132791516,23270454856278),(22338132791517,7737358716299)]
theorem witness_r23_a7_b13 : 6 ≤ diffUnif 46 8321 := by
  have h : points_r23_a7_b13.toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 46 120789156329401 46 8321 1 points_r23_a7_b13 inverse_r23_a7_b13
    (by decide) (by decide) model46 (by decide +kernel)
#print axioms witness_r23_a7_b13

def points_r23_a8_b11 : List Nat := [19952168254529, 19952168254528, 23394806015421, 23394806015420, 7097326431389, 7097326431388]
def inverse_r23_a8_b11 : Nat → Nat := invAt [(1,1),(8119618673148,21107259775405),(8119618673149,22339950343989),(21111886891296,8177922883886),(21111886891297,23454924682595),(22338132791516,23270454856278),(22338132791517,7737358716299)]
theorem witness_r23_a8_b11 : 6 ≤ diffUnif 46 2147485697 := by
  have h : points_r23_a8_b11.toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 46 120789156329401 46 2147485697 1 points_r23_a8_b11 inverse_r23_a8_b11
    (by decide) (by decide) model46 (by decide +kernel)
#print axioms witness_r23_a8_b11

def points_r23_a9_b20 : List Nat := [19952168254529, 19952168254528, 23394806015421, 23394806015420, 7097326431389, 7097326431388]
def inverse_r23_a9_b20 : Nat → Nat := invAt [(1,1),(8119618673148,21107259775405),(8119618673149,22339950343989),(21111886891296,8177922883886),(21111886891297,23454924682595),(22338132791516,23270454856278),(22338132791517,7737358716299)]
theorem witness_r23_a9_b20 : 6 ≤ diffUnif 46 8796093022721 := by
  have h : points_r23_a9_b20.toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 46 120789156329401 46 8796093022721 1 points_r23_a9_b20 inverse_r23_a9_b20
    (by decide) (by decide) model46 (by decide +kernel)
#print axioms witness_r23_a9_b20

def points_r23_a17_b21 : List Nat := [19952168254529, 19952168254528, 23394806015421, 23394806015420, 7097326431389, 7097326431388]
def inverse_r23_a17_b21 : Nat → Nat := invAt [(1,1),(8119618673148,21107259775405),(8119618673149,22339950343989),(21111886891296,8177922883886),(21111886891297,23454924682595),(22338132791516,23270454856278),(22338132791517,7737358716299)]
theorem witness_r23_a17_b21 : 6 ≤ diffUnif 46 2228225 := by
  have h : points_r23_a17_b21.toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 46 120789156329401 46 2228225 1 points_r23_a17_b21 inverse_r23_a17_b21
    (by decide) (by decide) model46 (by decide +kernel)
#print axioms witness_r23_a17_b21

end MathFleet.W104.ReciprocalOddFold
