prelude
import PackedLag32Page56

namespace Rule30PackedLag32
open Rule30PackedShoot (layers next)
open Rule30AlignedSection (impossible)

def row64 : List Nat := [0xccdc6b369c3769c0,0x6676c19c369dc36a]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem checked64 : next 32 row63=row64 := by decide +kernel
theorem layer64 : layers 32 64=row64 :=
  (congrArg (next 32) layer63).trans checked64

def row65 : List Nat := [0x6c6cdccdc66676cc,0xc6c676676cccdc66]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem checked65 : next 32 row64=row65 := by decide +kernel
theorem layer65 : layers 32 65=row65 :=
  (congrArg (next 32) layer64).trans checked65

def row66 : List Nat := [0xd9ac6c6c670db06c,0x7306c6c6cda71ac6]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem checked66 : next 32 row65=row66 := by decide +kernel
theorem layer66 : layers 32 66=row66 :=
  (congrArg (next 32) layer65).trans checked66

def row67 : List Nat := [0xcccd9acd99db3730,0x6667306733719d9a,0x69d9acd9a66c19ac,0xc37306730cc6b306]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem checked67 : next 32 row66=row67 := by decide +kernel
theorem layer67 : layers 32 67=row67 :=
  (congrArg (next 32) layer66).trans checked67

def row68 : List Nat := [0x70db19a6666699c0,0xda71b30ccccc336a,0x6c6c3733699ccccc,0xc6c69d99c3366666,0x6666671b33301b30,0xcccccdb1999ab19a]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem checked68 : next 32 row67=row68 := by decide +kernel
theorem layer68 : layers 32 68=row68 :=
  (congrArg (next 32) layer67).trans checked68

def row69 : List Nat := [0xc0cc1b3333331b00,0x6a66b1999999b1aa,0xcd9a99c331b0da70,0x673033699b1a70da,0xc6c6c6b369c019c0,0x6c6c6c19c36ab36a]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem checked69 : next 32 row68=row69 := by decide +kernel
theorem layer69 : layers 32 69=row69 :=
  (congrArg (next 32) layer68).trans checked69

def row70 : List Nat := [0xcc6cc1b1b1b19ccc,0x66c66b1b1b1b3666,0xc69dc331b366c0cc,0x6c37699b19cc6a66]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem checked70 : next 32 row69=row70 := by decide +kernel
theorem layer70 : layers 32 70=row70 :=
  (congrArg (next 32) layer69).trans checked70

def row71 : List Nat := []

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem checked71 : next 32 row70=row71 := by decide +kernel
theorem layer71 : layers 32 71=row71 :=
  (congrArg (next 32) layer70).trans checked71


end Rule30PackedLag32
#print axioms Rule30PackedLag32.layer71
