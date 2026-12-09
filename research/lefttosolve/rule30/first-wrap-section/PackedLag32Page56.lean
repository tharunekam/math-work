prelude
import PackedLag32Page48

namespace Rule30PackedLag32
open Rule30PackedShoot (layers next)
open Rule30AlignedSection (impossible)

def row56 : List Nat := [0xcccccc19cc6a66c0,0x666666b366c0cc6a,0x76c36b366a66c0cc,0xdc69c19cc0cc6a66,0xdb19a666b36666c0,0x71b30ccc19cccc6a,0xc69d99c19cc000cc,0x6c37336b366aaa66]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem checked56 : next 32 row55=row56 := by decide +kernel
theorem layer56 : layers 32 56=row56 :=
  (congrArg (next 32) layer55).trans checked56

def row57 : List Nat := [0xda70dab1a7333300,0x70da701b0d9999aa,0x6c6c6cc33300dacc,0xc6c6c66999aa7066,0x6cdc66999999aa70,0xc676cc33333300da,0xc19c0da76670dacc,0x6b36a70dccda7066]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem checked57 : next 32 row56=row57 := by decide +kernel
theorem layer57 : layers 32 57=row57 :=
  (congrArg (next 32) layer56).trans checked57

def row58 : List Nat := [0x671ac666666666c0,0xcdb06ccccccccc6a]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem checked58 : next 32 row57=row58 := by decide +kernel
theorem layer58 : layers 32 58=row58 :=
  (congrArg (next 32) layer57).trans checked58

def row59 : List Nat := [0x719d9a70da70dacc,0xdb3730da70da7066]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem checked59 : next 32 row58=row59 := by decide +kernel
theorem layer59 : layers 32 59=row59 :=
  (congrArg (next 32) layer58).trans checked59

def row60 : List Nat := [0x6699c0cc6a66c06c,0xcc336a66c0cc6ac6]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem checked60 : next 32 row59=row60 := by decide +kernel
theorem layer60 : layers 32 60=row60 :=
  (congrArg (next 32) layer59).trans checked60

def row61 : List Nat := [0xda9c66c6770d99ac,0x7036cc6cdda73306]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem checked61 : next 32 row60=row61 := by decide +kernel
theorem layer61 : layers 32 61=row61 :=
  (congrArg (next 32) layer60).trans checked61

def row62 : List Nat := [0xc0330d9a666c36ac,0x6a99a730ccc69c06]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem checked62 : next 32 row61=row62 := by decide +kernel
theorem layer62 : layers 32 62=row62 :=
  (congrArg (next 32) layer61).trans checked62

def row63 : List Nat := [0xddc371b333303330,0x7769db19999a999a]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem checked63 : next 32 row62=row63 := by decide +kernel
theorem layer63 : layers 32 63=row63 :=
  (congrArg (next 32) layer62).trans checked63


end Rule30PackedLag32
#print axioms Rule30PackedLag32.layer63
