prelude
import SectionShoot

namespace Rule30SectionLag16
open Rule30SectionShoot (History layers next)
open Rule30PairSeparation (RuleLaw)
open Rule30PairedRecords (Agrees)

private def decode : Nat → Nat → History
  | 0,_ => []
  | d+1,n => (n.testBit 0,n.testBit 1)::decode d (n/4)

private def row0 := ([0xaaaaaaaa] : List Nat).map (decode 16)
private def row1 := ([0xcccccccc,0x66666666] : List Nat).map (decode 16)
private def row2 := ([0xda70da70,0x70da70da,0x6c6c6c6c,0xc6c6c6c6] : List Nat).map (decode 16)
private def row3 := ([0xcc6a66c0,0x66c0cc6a,0x6a66c0cc,0xc0cc6a66,0x67306730,0xcd9acd9a,0xd9acd9ac,0x73067306] : List Nat).map (decode 16)
private def row4 := ([0xc69d99c0,0x6c37336a,0x71b30ccc,0xdb19a666,0x66671b30,0xcccdb19a,0xc37336ac,0x69d99c06] : List Nat).map (decode 16)
private def row5 := ([0x731b1b00,0xd9b1b1aa,0x676c36cc,0xcdc69c66,0x6c6c19c0,0xc6c6b36a,0xda719ccc,0x70db3666] : List Nat).map (decode 16)
private def row6 := ([0xccc19ccc,0x666b3666,0xc6cdc670,0x6c676cda,0x67301b00,0xcd9ab1aa,0xcc6b1a70,0x66c1b0da] : List Nat).map (decode 16)
private def row7 := ([0x673330cc,0xcd999a66,0xc69dcc00,0x6c3766aa,0xdb199ccc,0x71b33666,0x6cdcc0cc,0xc6766a66] : List Nat).map (decode 16)
private def row8 := ([0x676c6ccc,0xcdc6c666,0xcc1b1a70,0x66b1b0da] : List Nat).map (decode 16)
private def row9 := ([0xc6cd9a70,0x6c6730da,0xdab366c0,0x7019cc6a] : List Nat).map (decode 16)
private def row10 := ([0xd9a666c0,0x730ccc6a,0xcd99c0cc,0x67336a66,0xccc33300,0x666999aa] : List Nat).map (decode 16)
private def row11 := ([0xc370dacc,0x69da7066,0x71b1aa70,0xdb1b00da,0x6c36cc6c,0xc69c66c6,0xda769c00,0x70dc36aa,0xc6cccccc,0x6c666666] : List Nat).map (decode 16)
private def row12 := ([0xdc6a6670,0x76c0ccda,0x6666c06c,0xcccc6ac6,0x6b3666c0,0xc19ccc6a,0x6a676ccc,0xc0cdc666] : List Nat).map (decode 16)
private def row13 := ([0xc6c67730,0x6c6cdd9a,0xcc333300,0x669999aa] : List Nat).map (decode 16)
private def row14 := ([0x6730cccc,0xcd9a6666,0x70369c00,0xda9c36aa,0x6ccccccc,0xc6666666] : List Nat).map (decode 16)
private def row15 := ([0x6a99b000,0xc0331aaa,0x66676ccc,0xcccdc666] : List Nat).map (decode 16)
private def row16 := ([0xccccc000,0x66666aaa,0x7769cccc,0xddc36666,0xda71ac6c,0x70db06c6] : List Nat).map (decode 16)
private def row17 := ([0xc6c6cccc,0x6c6c6666,0xc6ccda70,0x6c6670da,0xccdc6c6c,0x6676c6c6] : List Nat).map (decode 16)
private def row18 := ([0xd9acda70,0x730670da,0x67306c6c,0xcd9ac6c6,0x6c6cd9ac,0xc6c67306] : List Nat).map (decode 16)
private def row19 := ([] : List Nat).map (decode 16)

set_option maxRecDepth 100000 in
private theorem layer0 : layers 16 0=row0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem step1 : next row0=row1 := by decide +kernel
private theorem layer1 : layers 16 1=row1 :=
  (congrArg next layer0).trans step1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem step2 : next row1=row2 := by decide +kernel
private theorem layer2 : layers 16 2=row2 :=
  (congrArg next layer1).trans step2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem step3 : next row2=row3 := by decide +kernel
private theorem layer3 : layers 16 3=row3 :=
  (congrArg next layer2).trans step3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem step4 : next row3=row4 := by decide +kernel
private theorem layer4 : layers 16 4=row4 :=
  (congrArg next layer3).trans step4

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem step5 : next row4=row5 := by decide +kernel
private theorem layer5 : layers 16 5=row5 :=
  (congrArg next layer4).trans step5

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem step6 : next row5=row6 := by decide +kernel
private theorem layer6 : layers 16 6=row6 :=
  (congrArg next layer5).trans step6

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem step7 : next row6=row7 := by decide +kernel
private theorem layer7 : layers 16 7=row7 :=
  (congrArg next layer6).trans step7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem step8 : next row7=row8 := by decide +kernel
private theorem layer8 : layers 16 8=row8 :=
  (congrArg next layer7).trans step8

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem step9 : next row8=row9 := by decide +kernel
private theorem layer9 : layers 16 9=row9 :=
  (congrArg next layer8).trans step9

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem step10 : next row9=row10 := by decide +kernel
private theorem layer10 : layers 16 10=row10 :=
  (congrArg next layer9).trans step10

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem step11 : next row10=row11 := by decide +kernel
private theorem layer11 : layers 16 11=row11 :=
  (congrArg next layer10).trans step11

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem step12 : next row11=row12 := by decide +kernel
private theorem layer12 : layers 16 12=row12 :=
  (congrArg next layer11).trans step12

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem step13 : next row12=row13 := by decide +kernel
private theorem layer13 : layers 16 13=row13 :=
  (congrArg next layer12).trans step13

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem step14 : next row13=row14 := by decide +kernel
private theorem layer14 : layers 16 14=row14 :=
  (congrArg next layer13).trans step14

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem step15 : next row14=row15 := by decide +kernel
private theorem layer15 : layers 16 15=row15 :=
  (congrArg next layer14).trans step15

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem step16 : next row15=row16 := by decide +kernel
private theorem layer16 : layers 16 16=row16 :=
  (congrArg next layer15).trans step16

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem step17 : next row16=row17 := by decide +kernel
private theorem layer17 : layers 16 17=row17 :=
  (congrArg next layer16).trans step17

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem step18 : next row17=row18 := by decide +kernel
private theorem layer18 : layers 16 18=row18 :=
  (congrArg next layer17).trans step18

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem step19 : next row18=row19 := by decide +kernel
private theorem layer19 : layers 16 19=row19 :=
  (congrArg next layer18).trans step19

theorem obstruction : Rule30AlignedSection.impossible 19 16 :=
  Rule30SectionShoot.empty_implies_impossible 16 19 layer19

theorem no_pair (x : Nat→Int→Bool) (ux : RuleLaw x) (seed : ∀z:Int,x 0 z=decide (z=0))
    (m : Nat) (age : 19≤m+1) (a : Agrees x (m+1)) : ¬Agrees x (m+16+1) := by
  intro b
  obtain ⟨v,hv,white⟩:=Rule30DiagonalReturn.return_section x ux seed m 16 19 age a b
  obtain ⟨j,hj,black⟩:=obstruction v hv
  exact Bool.noConfusion (black.symm.trans (white j hj))

end Rule30SectionLag16
#print axioms Rule30SectionLag16.obstruction
#print axioms Rule30SectionLag16.no_pair
