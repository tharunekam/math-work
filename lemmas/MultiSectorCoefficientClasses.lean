import MultiSectorCoefficientSign
import MultiSectorCoefficientTail
import MultiSectorCoefficientIdentity

namespace MultiSectorCoefficientClasses

open MultiSectorCoefficientEnvelope MultiSectorCoefficientIdentity

/-- n divided by its radical is the least exponent in either Möbius product. -/
def firstIndex (n : Nat) : Nat :=
  n / ((divisors n).filter (fun p => (divisors p).length == 2)).prod

private noncomputable def valid (n : Nat) : Bool :=
  let m := firstIndex n
  let ps := positive n
  let ns := negative n
  (0 < m) && (ps++ns).all (fun t => m ≤ t) &&
    (if primeCount n % 2 = 0 then ps.contains m && ns.all (fun t => m<t)
     else ns.contains m && ps.all (fun t => m<t))

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem valid_0 : ∀ j : Fin 10, valid (2*(0+j.val)+1) = true := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem valid_1 : ∀ j : Fin 10, valid (2*(10+j.val)+1) = true := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem valid_2 : ∀ j : Fin 10, valid (2*(20+j.val)+1) = true := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem valid_3 : ∀ j : Fin 10, valid (2*(30+j.val)+1) = true := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem valid_4 : ∀ j : Fin 10, valid (2*(40+j.val)+1) = true := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem valid_5 : ∀ j : Fin 10, valid (2*(50+j.val)+1) = true := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem valid_6 : ∀ j : Fin 10, valid (2*(60+j.val)+1) = true := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem valid_7 : ∀ j : Fin 10, valid (2*(70+j.val)+1) = true := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem valid_8 : ∀ j : Fin 10, valid (2*(80+j.val)+1) = true := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem valid_9 : ∀ j : Fin 10, valid (2*(90+j.val)+1) = true := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem valid_10 : ∀ j : Fin 10, valid (2*(100+j.val)+1) = true := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem valid_11 : ∀ j : Fin 10, valid (2*(110+j.val)+1) = true := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem valid_12 : ∀ j : Fin 10, valid (2*(120+j.val)+1) = true := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem valid_13 : ∀ j : Fin 10, valid (2*(130+j.val)+1) = true := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem valid_14 : ∀ j : Fin 10, valid (2*(140+j.val)+1) = true := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem valid_15 : ∀ j : Fin 10, valid (2*(150+j.val)+1) = true := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem valid_16 : ∀ j : Fin 10, valid (2*(160+j.val)+1) = true := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem valid_17 : ∀ j : Fin 10, valid (2*(170+j.val)+1) = true := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem valid_18 : ∀ j : Fin 10, valid (2*(180+j.val)+1) = true := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem valid_19 : ∀ j : Fin 10, valid (2*(190+j.val)+1) = true := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem valid_20 : ∀ j : Fin 10, valid (2*(200+j.val)+1) = true := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem valid_21 : ∀ j : Fin 10, valid (2*(210+j.val)+1) = true := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem valid_22 : ∀ j : Fin 10, valid (2*(220+j.val)+1) = true := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem valid_23 : ∀ j : Fin 10, valid (2*(230+j.val)+1) = true := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem valid_24 : ∀ j : Fin 10, valid (2*(240+j.val)+1) = true := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem valid_25 : ∀ j : Fin 10, valid (2*(250+j.val)+1) = true := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem valid_26 : ∀ j : Fin 10, valid (2*(260+j.val)+1) = true := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem valid_27 : ∀ j : Fin 10, valid (2*(270+j.val)+1) = true := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem valid_28 : ∀ j : Fin 10, valid (2*(280+j.val)+1) = true := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem valid_29 : ∀ j : Fin 10, valid (2*(290+j.val)+1) = true := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem valid_30 : ∀ j : Fin 10, valid (2*(300+j.val)+1) = true := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem valid_31 : ∀ j : Fin 10, valid (2*(310+j.val)+1) = true := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem valid_32 : ∀ j : Fin 10, valid (2*(320+j.val)+1) = true := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem valid_33 : ∀ j : Fin 10, valid (2*(330+j.val)+1) = true := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem valid_34 : ∀ j : Fin 10, valid (2*(340+j.val)+1) = true := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem valid_35 : ∀ j : Fin 10, valid (2*(350+j.val)+1) = true := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem valid_36 : ∀ j : Fin 10, valid (2*(360+j.val)+1) = true := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem valid_37 : ∀ j : Fin 10, valid (2*(370+j.val)+1) = true := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem valid_38 : ∀ j : Fin 10, valid (2*(380+j.val)+1) = true := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem valid_39 : ∀ j : Fin 10, valid (2*(390+j.val)+1) = true := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem valid_40 : ∀ j : Fin 10, valid (2*(400+j.val)+1) = true := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem valid_41 : ∀ j : Fin 10, valid (2*(410+j.val)+1) = true := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem valid_42 : ∀ j : Fin 10, valid (2*(420+j.val)+1) = true := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem valid_43 : ∀ j : Fin 10, valid (2*(430+j.val)+1) = true := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem valid_44 : ∀ j : Fin 10, valid (2*(440+j.val)+1) = true := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem valid_45 : ∀ j : Fin 10, valid (2*(450+j.val)+1) = true := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem valid_46 : ∀ j : Fin 10, valid (2*(460+j.val)+1) = true := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem valid_47 : ∀ j : Fin 10, valid (2*(470+j.val)+1) = true := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem valid_48 : ∀ j : Fin 10, valid (2*(480+j.val)+1) = true := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem valid_49 : ∀ j : Fin 10, valid (2*(490+j.val)+1) = true := by
  decide +kernel

private theorem entries (i : Fin 500) : valid (2*i.val+1) = true := by
  by_cases h0_50 : i.val < 250
  ·
    by_cases h0_25 : i.val < 120
    ·
      by_cases h0_12 : i.val < 60
      ·
        by_cases h0_6 : i.val < 30
        ·
          by_cases h0_3 : i.val < 10
          ·
            have hindex : 0 + (i.val - 0) = i.val := by omega
            simpa only [Fin.val_mk,hindex] using valid_0 ⟨i.val - 0, by omega⟩
          ·
            by_cases h1_3 : i.val < 20
            ·
              have hindex : 10 + (i.val - 10) = i.val := by omega
              simpa only [Fin.val_mk,hindex] using valid_1 ⟨i.val - 10, by omega⟩
            ·
              have hindex : 20 + (i.val - 20) = i.val := by omega
              simpa only [Fin.val_mk,hindex] using valid_2 ⟨i.val - 20, by omega⟩
        ·
          by_cases h3_6 : i.val < 40
          ·
            have hindex : 30 + (i.val - 30) = i.val := by omega
            simpa only [Fin.val_mk,hindex] using valid_3 ⟨i.val - 30, by omega⟩
          ·
            by_cases h4_6 : i.val < 50
            ·
              have hindex : 40 + (i.val - 40) = i.val := by omega
              simpa only [Fin.val_mk,hindex] using valid_4 ⟨i.val - 40, by omega⟩
            ·
              have hindex : 50 + (i.val - 50) = i.val := by omega
              simpa only [Fin.val_mk,hindex] using valid_5 ⟨i.val - 50, by omega⟩
      ·
        by_cases h6_12 : i.val < 90
        ·
          by_cases h6_9 : i.val < 70
          ·
            have hindex : 60 + (i.val - 60) = i.val := by omega
            simpa only [Fin.val_mk,hindex] using valid_6 ⟨i.val - 60, by omega⟩
          ·
            by_cases h7_9 : i.val < 80
            ·
              have hindex : 70 + (i.val - 70) = i.val := by omega
              simpa only [Fin.val_mk,hindex] using valid_7 ⟨i.val - 70, by omega⟩
            ·
              have hindex : 80 + (i.val - 80) = i.val := by omega
              simpa only [Fin.val_mk,hindex] using valid_8 ⟨i.val - 80, by omega⟩
        ·
          by_cases h9_12 : i.val < 100
          ·
            have hindex : 90 + (i.val - 90) = i.val := by omega
            simpa only [Fin.val_mk,hindex] using valid_9 ⟨i.val - 90, by omega⟩
          ·
            by_cases h10_12 : i.val < 110
            ·
              have hindex : 100 + (i.val - 100) = i.val := by omega
              simpa only [Fin.val_mk,hindex] using valid_10 ⟨i.val - 100, by omega⟩
            ·
              have hindex : 110 + (i.val - 110) = i.val := by omega
              simpa only [Fin.val_mk,hindex] using valid_11 ⟨i.val - 110, by omega⟩
    ·
      by_cases h12_25 : i.val < 180
      ·
        by_cases h12_18 : i.val < 150
        ·
          by_cases h12_15 : i.val < 130
          ·
            have hindex : 120 + (i.val - 120) = i.val := by omega
            simpa only [Fin.val_mk,hindex] using valid_12 ⟨i.val - 120, by omega⟩
          ·
            by_cases h13_15 : i.val < 140
            ·
              have hindex : 130 + (i.val - 130) = i.val := by omega
              simpa only [Fin.val_mk,hindex] using valid_13 ⟨i.val - 130, by omega⟩
            ·
              have hindex : 140 + (i.val - 140) = i.val := by omega
              simpa only [Fin.val_mk,hindex] using valid_14 ⟨i.val - 140, by omega⟩
        ·
          by_cases h15_18 : i.val < 160
          ·
            have hindex : 150 + (i.val - 150) = i.val := by omega
            simpa only [Fin.val_mk,hindex] using valid_15 ⟨i.val - 150, by omega⟩
          ·
            by_cases h16_18 : i.val < 170
            ·
              have hindex : 160 + (i.val - 160) = i.val := by omega
              simpa only [Fin.val_mk,hindex] using valid_16 ⟨i.val - 160, by omega⟩
            ·
              have hindex : 170 + (i.val - 170) = i.val := by omega
              simpa only [Fin.val_mk,hindex] using valid_17 ⟨i.val - 170, by omega⟩
      ·
        by_cases h18_25 : i.val < 210
        ·
          by_cases h18_21 : i.val < 190
          ·
            have hindex : 180 + (i.val - 180) = i.val := by omega
            simpa only [Fin.val_mk,hindex] using valid_18 ⟨i.val - 180, by omega⟩
          ·
            by_cases h19_21 : i.val < 200
            ·
              have hindex : 190 + (i.val - 190) = i.val := by omega
              simpa only [Fin.val_mk,hindex] using valid_19 ⟨i.val - 190, by omega⟩
            ·
              have hindex : 200 + (i.val - 200) = i.val := by omega
              simpa only [Fin.val_mk,hindex] using valid_20 ⟨i.val - 200, by omega⟩
        ·
          by_cases h21_25 : i.val < 230
          ·
            by_cases h21_23 : i.val < 220
            ·
              have hindex : 210 + (i.val - 210) = i.val := by omega
              simpa only [Fin.val_mk,hindex] using valid_21 ⟨i.val - 210, by omega⟩
            ·
              have hindex : 220 + (i.val - 220) = i.val := by omega
              simpa only [Fin.val_mk,hindex] using valid_22 ⟨i.val - 220, by omega⟩
          ·
            by_cases h23_25 : i.val < 240
            ·
              have hindex : 230 + (i.val - 230) = i.val := by omega
              simpa only [Fin.val_mk,hindex] using valid_23 ⟨i.val - 230, by omega⟩
            ·
              have hindex : 240 + (i.val - 240) = i.val := by omega
              simpa only [Fin.val_mk,hindex] using valid_24 ⟨i.val - 240, by omega⟩
  ·
    by_cases h25_50 : i.val < 370
    ·
      by_cases h25_37 : i.val < 310
      ·
        by_cases h25_31 : i.val < 280
        ·
          by_cases h25_28 : i.val < 260
          ·
            have hindex : 250 + (i.val - 250) = i.val := by omega
            simpa only [Fin.val_mk,hindex] using valid_25 ⟨i.val - 250, by omega⟩
          ·
            by_cases h26_28 : i.val < 270
            ·
              have hindex : 260 + (i.val - 260) = i.val := by omega
              simpa only [Fin.val_mk,hindex] using valid_26 ⟨i.val - 260, by omega⟩
            ·
              have hindex : 270 + (i.val - 270) = i.val := by omega
              simpa only [Fin.val_mk,hindex] using valid_27 ⟨i.val - 270, by omega⟩
        ·
          by_cases h28_31 : i.val < 290
          ·
            have hindex : 280 + (i.val - 280) = i.val := by omega
            simpa only [Fin.val_mk,hindex] using valid_28 ⟨i.val - 280, by omega⟩
          ·
            by_cases h29_31 : i.val < 300
            ·
              have hindex : 290 + (i.val - 290) = i.val := by omega
              simpa only [Fin.val_mk,hindex] using valid_29 ⟨i.val - 290, by omega⟩
            ·
              have hindex : 300 + (i.val - 300) = i.val := by omega
              simpa only [Fin.val_mk,hindex] using valid_30 ⟨i.val - 300, by omega⟩
      ·
        by_cases h31_37 : i.val < 340
        ·
          by_cases h31_34 : i.val < 320
          ·
            have hindex : 310 + (i.val - 310) = i.val := by omega
            simpa only [Fin.val_mk,hindex] using valid_31 ⟨i.val - 310, by omega⟩
          ·
            by_cases h32_34 : i.val < 330
            ·
              have hindex : 320 + (i.val - 320) = i.val := by omega
              simpa only [Fin.val_mk,hindex] using valid_32 ⟨i.val - 320, by omega⟩
            ·
              have hindex : 330 + (i.val - 330) = i.val := by omega
              simpa only [Fin.val_mk,hindex] using valid_33 ⟨i.val - 330, by omega⟩
        ·
          by_cases h34_37 : i.val < 350
          ·
            have hindex : 340 + (i.val - 340) = i.val := by omega
            simpa only [Fin.val_mk,hindex] using valid_34 ⟨i.val - 340, by omega⟩
          ·
            by_cases h35_37 : i.val < 360
            ·
              have hindex : 350 + (i.val - 350) = i.val := by omega
              simpa only [Fin.val_mk,hindex] using valid_35 ⟨i.val - 350, by omega⟩
            ·
              have hindex : 360 + (i.val - 360) = i.val := by omega
              simpa only [Fin.val_mk,hindex] using valid_36 ⟨i.val - 360, by omega⟩
    ·
      by_cases h37_50 : i.val < 430
      ·
        by_cases h37_43 : i.val < 400
        ·
          by_cases h37_40 : i.val < 380
          ·
            have hindex : 370 + (i.val - 370) = i.val := by omega
            simpa only [Fin.val_mk,hindex] using valid_37 ⟨i.val - 370, by omega⟩
          ·
            by_cases h38_40 : i.val < 390
            ·
              have hindex : 380 + (i.val - 380) = i.val := by omega
              simpa only [Fin.val_mk,hindex] using valid_38 ⟨i.val - 380, by omega⟩
            ·
              have hindex : 390 + (i.val - 390) = i.val := by omega
              simpa only [Fin.val_mk,hindex] using valid_39 ⟨i.val - 390, by omega⟩
        ·
          by_cases h40_43 : i.val < 410
          ·
            have hindex : 400 + (i.val - 400) = i.val := by omega
            simpa only [Fin.val_mk,hindex] using valid_40 ⟨i.val - 400, by omega⟩
          ·
            by_cases h41_43 : i.val < 420
            ·
              have hindex : 410 + (i.val - 410) = i.val := by omega
              simpa only [Fin.val_mk,hindex] using valid_41 ⟨i.val - 410, by omega⟩
            ·
              have hindex : 420 + (i.val - 420) = i.val := by omega
              simpa only [Fin.val_mk,hindex] using valid_42 ⟨i.val - 420, by omega⟩
      ·
        by_cases h43_50 : i.val < 460
        ·
          by_cases h43_46 : i.val < 440
          ·
            have hindex : 430 + (i.val - 430) = i.val := by omega
            simpa only [Fin.val_mk,hindex] using valid_43 ⟨i.val - 430, by omega⟩
          ·
            by_cases h44_46 : i.val < 450
            ·
              have hindex : 440 + (i.val - 440) = i.val := by omega
              simpa only [Fin.val_mk,hindex] using valid_44 ⟨i.val - 440, by omega⟩
            ·
              have hindex : 450 + (i.val - 450) = i.val := by omega
              simpa only [Fin.val_mk,hindex] using valid_45 ⟨i.val - 450, by omega⟩
        ·
          by_cases h46_50 : i.val < 480
          ·
            by_cases h46_48 : i.val < 470
            ·
              have hindex : 460 + (i.val - 460) = i.val := by omega
              simpa only [Fin.val_mk,hindex] using valid_46 ⟨i.val - 460, by omega⟩
            ·
              have hindex : 470 + (i.val - 470) = i.val := by omega
              simpa only [Fin.val_mk,hindex] using valid_47 ⟨i.val - 470, by omega⟩
          ·
            by_cases h48_50 : i.val < 490
            ·
              have hindex : 480 + (i.val - 480) = i.val := by omega
              simpa only [Fin.val_mk,hindex] using valid_48 ⟨i.val - 480, by omega⟩
            ·
              have hindex : 490 + (i.val - 490) = i.val := by omega
              simpa only [Fin.val_mk,hindex] using valid_49 ⟨i.val - 490, by omega⟩

private theorem entry {n : Nat} (odd : n%2=1) (hi : n≤999) : valid n = true := by
  have e : 2*(n/2)+1 = n := by omega
  simpa only [e] using entries ⟨n/2,by omega⟩

/-- The factor with the smallest exponent determines the sign. -/
theorem parity_sign {n A : Nat} (hA : 4 ≤ A) (odd : n%2=1) (hi : n≤999)
    (f : Nat → Nat)
    (factor : ∀ t ∈ positive n ++ negative n, ((divisors t).map f).prod = A^t+1) :
    (primeCount n % 2 = 0 → A^(totient n) < f n) ∧
    (primeCount n % 2 = 1 → f n < A^(totient n)) := by
  have e := entry odd hi
  have F := (factor_identity A f odd hi factor).symm
  have L : A^(totient n)*powerProduct A (negative n) = powerProduct A (positive n) := by
    have eq (xs : List Nat) : powerProduct A xs = A^xs.sum := by
      induction xs with
      | nil => simp [powerProduct]
      | cons i xs ih => simpa [powerProduct, Nat.pow_add] using congrArg (A^i * ·) ih
    simp only [eq, ← Nat.pow_add, degree_balance odd hi]
  have N := (indices_spec odd hi).1
  constructor
  · intro parity
    simp only [valid,parity,↓reduceIte,Bool.and_eq_true,List.contains_iff_mem,
      List.all_eq_true,decide_eq_true_eq] at e
    exact MultiSectorCoefficientSign.coefficient_gt hA _ _ e.2.1
      (N.sublist (List.sublist_append_right ..)) e.2.2 F L
  · intro parity
    simp only [valid,parity,show ¬ (1 : Nat) = 0 by decide,↓reduceIte,
      Bool.and_eq_true,List.contains_iff_mem,List.all_eq_true,decide_eq_true_eq] at e
    exact MultiSectorCoefficientSign.coefficient_lt hA _ _ e.2.1
      (N.sublist (List.sublist_append_left ..)) e.2.2 F L

/-- The sector's least Möbius exponent multiplies the range of the strict
lower estimate. This applies on either side of the leading monomial. -/
theorem radical_lower {n D k : Nat} (odd : n%2=1) (hi : n≤999)
    (bound : D<k*firstIndex n) (f : Nat → Nat)
    (factor : ∀ t ∈ positive n ++ negative n, ((divisors t).map f).prod = (53^k)^t+1) :
    (53^D-1)*(53^k)^(totient n) < 53^D*f n := by
  have e := entry odd hi
  simp only [valid,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at e
  have N := (indices_spec odd hi).1
  exact MultiSectorCoefficientTail.strict_lower e.1.1 bound _ _
    (N.sublist (List.sublist_append_right ..))
    (fun i hi => e.1.2 i (List.mem_append_right _ hi))
    (factor_identity _ f odd hi factor).symm (degree_balance odd hi).symm

end MultiSectorCoefficientClasses
