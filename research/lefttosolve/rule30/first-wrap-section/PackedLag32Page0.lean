prelude
import PackedShoot

namespace Rule30PackedLag32
open Rule30PackedShoot (layers next)
open Rule30AlignedSection (impossible)

def row0 : List Nat := [0xaaaaaaaaaaaaaaaa]
theorem layer0 : layers 32 0=row0 := by decide +kernel

def row1 : List Nat := [0xcccccccccccccccc,0x6666666666666666]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem checked1 : next 32 row0=row1 := by decide +kernel
theorem layer1 : layers 32 1=row1 :=
  (congrArg (next 32) layer0).trans checked1

def row2 : List Nat := [0xda70da70da70da70,0x70da70da70da70da,0x6c6c6c6c6c6c6c6c,0xc6c6c6c6c6c6c6c6]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem checked2 : next 32 row1=row2 := by decide +kernel
theorem layer2 : layers 32 2=row2 :=
  (congrArg (next 32) layer1).trans checked2

def row3 : List Nat := [0xcc6a66c0cc6a66c0,0x66c0cc6a66c0cc6a,0x6a66c0cc6a66c0cc,0xc0cc6a66c0cc6a66,0x6730673067306730,0xcd9acd9acd9acd9a,0xd9acd9acd9acd9ac,0x7306730673067306]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem checked3 : next 32 row2=row3 := by decide +kernel
theorem layer3 : layers 32 3=row3 :=
  (congrArg (next 32) layer2).trans checked3

def row4 : List Nat := [0xdacc6cdda7333300,0x7066c6770d9999aa,0x6cdda7333300dacc,0xc6770d9999aa7066,0x66c6770d9999aa70,0xcc6cdda7333300da,0xdda7333300dacc6c,0x770d9999aa7066c6,0x6c37336ac69d99c0,0xc69d99c06c37336a,0xdb19a66671b30ccc,0x71b30cccdb19a666,0xcccdb19a66671b30,0x66671b30cccdb19a,0x69d99c06c37336ac,0xc37336ac69d99c06]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem checked4 : next 32 row3=row4 := by decide +kernel
theorem layer4 : layers 32 4=row4 :=
  (congrArg (next 32) layer3).trans checked4

def row5 : List Nat := [0xcdc69c66731b1b00,0x676c36ccd9b1b1aa,0x731b1b00676c36cc,0xd9b1b1aacdc69c66,0xcc1b33333669da70,0x66b199999cc370da,0x6b36a70db3666c6c,0xc19c0da719ccc6c6,0xda719ccc6c6c19c0,0x70db3666c6c6b36a,0x6c6c19c0da719ccc,0xc6c6b36a70db3666,0xcccccdd9a99c3330,0x666667730336999a,0x76c36ccd9b1b1aac,0xdc69c66731b1b006]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem checked5 : next 32 row4=row5 := by decide +kernel
theorem layer5 : layers 32 5=row5 :=
  (congrArg (next 32) layer4).trans checked5

def row6 : List Nat := [0x71accd999c19cc00,0xdb06673336b366aa,0xc6cdc670ccc19ccc,0x6c676cda666b3666,0xdab369c36c6666c0,0x7019c369c6cccc6a,0xc66b1b1b1a76c0cc,0x6cc1b1b1b0dc6a66,0xcc3333719c6c6730,0x669999db36c6cd9a,0xdccddb336670d9ac,0x76677199ccda7306,0xcc6b1a7067301b00,0x66c1b0dacd9ab1aa,0xc0cc3333067336cc,0x6a669999acd99c66,0x67301b00cc6b1a70,0xcd9ab1aa66c1b0da,0x730669999db36c6c,0xd9acc3333719c6c6]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem checked6 : next 32 row5=row6 := by decide +kernel
theorem layer6 : layers 32 6=row6 :=
  (congrArg (next 32) layer5).trans checked6

def row7 : List Nat := [0x66ac6c36999c6ccc,0xcc06c69c3336c666,0xd9a673370dab1a70,0x730cd99da701b0da,0x6ab1a99b0670dacc,0xc01b0331acda7066,0xcdab366b371acc6c,0x67019cc19db066c6,0x70369c6b1acd99c0,0xda9c36c1b067336a,0x6c6c6b1b0db336ac,0xc6c6c1b1a7199c06,0x6cdcc0ccdb199ccc,0xc6766a6671b33666,0xcc6ccccccdb1b06c,0x66c66666671b1ac6,0xdb199ccc6cdcc0cc,0x71b33666c6766a66,0xc37331b1b19c6730,0x69d99b1b1b36cd9a]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem checked7 : next 32 row6=row7 := by decide +kernel
theorem layer7 : layers 32 7=row7 :=
  (congrArg (next 32) layer6).trans checked7


end Rule30PackedLag32
#print axioms Rule30PackedLag32.layer7
