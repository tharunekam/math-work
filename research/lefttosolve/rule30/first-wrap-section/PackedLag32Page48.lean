prelude
import PackedLag32Page40

namespace Rule30PackedLag32
open Rule30PackedShoot (layers next)
open Rule30AlignedSection (impossible)

def row48 : List Nat := [0xd99c369ddb30d9ac,0x73369c37719a7306,0xcccdd9a99b1b3730,0x6667730331b19d9a,0xcddb30d9acd9aa70,0x67719a73067300da,0xd999d99acd9acc6c,0x73337330673066c6,0x6c677666669c6730,0xc6cddccccc36cd9a,0x6666673336c19acc,0xcccccd999c6b3066,0xc6699999c19c3330,0x6cc333336b36999a]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem checked48 : next 32 row47=row48 := by decide +kernel
theorem layer48 : layers 32 48=row48 :=
  (congrArg (next 32) layer47).trans checked48

def row49 : List Nat := [0x66676ccccc371b30,0xcccdc666669db19a,0xc36ccdc6c1b336ac,0x69c6676c6b199c06,0x70db1b31b36699c0,0xda71b19b19cc336a,0xccccccccdb19a730,0x6666666671b30d9a,0x670369c3336ccccc,0xcda9c36999c66666]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem checked49 : next 32 row48=row49 := by decide +kernel
theorem layer49 : layers 32 49=row49 :=
  (congrArg (next 32) layer48).trans checked49

def row50 : List Nat := [0x6c6c670da76c19c0,0xc6c6cda70dc6b36a,0x76cda673019c3330,0xdc670cd9ab36999a,0xccd9999acc1b1aac,0x6673333066b1b006,0x70da70da66b199c0,0xda70da70cc1b336a,0xc6c6c6c6c19c0ccc,0x6c6c6c6c6b36a666,0x6c0331a9c330da70,0xc6a99b03699a70da,0x719b0331b1ac6c6c,0xdb31a99b1b06c6c6]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem checked50 : next 32 row49=row50 := by decide +kernel
theorem layer50 : layers 32 50=row50 :=
  (congrArg (next 32) layer49).trans checked50

def row51 : List Nat := [0xc0cc6a66c66b1b00,0x6a66c0cc6cc1b1aa,0xd9acd9acdccdda70,0x73067306766770da,0xd99b19dc6666c0cc,0x7331b376cccc6a66,0x6b19dc366b306730,0xc1b3769cc19acd9a]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem checked51 : next 32 row50=row51 := by decide +kernel
theorem layer51 : layers 32 51=row51 :=
  (congrArg (next 32) layer50).trans checked51

def row52 : List Nat := [0x66671b30cda666c0,0xcccdb19a670ccc6a,0x69d99c06c6c6c0cc,0xc37336ac6c6c6a66,0xc36b36c670dacc6c,0x69c19c6cda7066c6]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem checked52 : next 32 row51=row52 := by decide +kernel
theorem layer52 : layers 32 52=row52 :=
  (congrArg (next 32) layer51).trans checked52

def row53 : List Nat := [0x6c6c19c0db333300,0xc6c6b36a719999aa,0xcccccdd9acd9aa70,0x66666773067300da]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem checked53 : next 32 row52=row53 := by decide +kernel
theorem layer53 : layers 32 53=row53 :=
  (congrArg (next 32) layer52).trans checked53

def row54 : List Nat := [0x67301b00cc369c00,0xcd9ab1aa669c36aa,0x730669999ccccccc,0xd9acc33336666666,0x70da71b19a6666c0,0xda70db1b30cccc6a,0x6c6c6c69d99c00cc,0xc6c6c6c37336aa66]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem checked54 : next 32 row53=row54 := by decide +kernel
theorem layer54 : layers 32 54=row54 :=
  (congrArg (next 32) layer53).trans checked54

def row55 : List Nat := [0xc69dcc00da99b000,0x6c3766aa70331aaa,0x71b33666c6676ccc,0xdb199ccc6ccdc666,0x69d99b1b1a70da70,0xc37331b1b0da70da,0xcccda9c36c6c6c6c,0x66670369c6c6c6c6,0xcc6a66b36a70dacc,0x66c0cc19c0da7066,0xcd9acd9b1b1aaa70,0x67306731b1b000da]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem checked55 : next 32 row54=row55 := by decide +kernel
theorem layer55 : layers 32 55=row55 :=
  (congrArg (next 32) layer54).trans checked55


end Rule30PackedLag32
#print axioms Rule30PackedLag32.layer55
