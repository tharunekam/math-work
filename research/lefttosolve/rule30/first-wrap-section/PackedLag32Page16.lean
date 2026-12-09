prelude
import PackedLag32Page8

namespace Rule30PackedLag32
open Rule30PackedShoot (layers next)
open Rule30AlignedSection (impossible)

def row16 : List Nat := [0x66b1b0ddd9ab1a70,0xcc1b1a777301b0da,0xc19c6c6667336c6c,0x6b36c6cccd99c6c6,0x66666c66773330cc,0xccccc6ccdd999a66]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem checked16 : next 32 row15=row16 := by decide +kernel
theorem layer16 : layers 32 16=row16 :=
  (congrArg (next 32) layer15).trans checked16

def row17 : List Nat := [0xc66b371b1b3366c0,0x6cc19db1b199cc6a,0x7019cc6c69dcc0cc,0xdab366c6c3766a66,0xdccd9ac6c69c6730,0x7667306c6c36cd9a,0xc6c6cd9999c36a70,0x6c6c67333369c0da]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem checked17 : next 32 row16=row17 := by decide +kernel
theorem layer17 : layers 32 17=row17 :=
  (congrArg (next 32) layer16).trans checked17

def row18 : List Nat := [0xc01b0d9acccdaa70,0x6ab1a730666700da,0xccc3330676c6cc6c,0x666999acdc6c66c6,0x670cccd9accd99c0,0xcda666730667336a]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem checked18 : next 32 row17=row18 := by decide +kernel
theorem layer18 : layers 32 18=row18 :=
  (congrArg (next 32) layer17).trans checked18

def row19 : List Nat := [0xccc199c06c6c00cc,0x666b336ac6c6aa66,0x70dc36ac6cd9a730,0xda769c06c6730d9a,0x6c6666671acd99ac,0xc6cccccdb0673306,0x6c0da71b30db1b00,0xc6a70db19a71b1aa,0xdb333336ac6c36cc,0x7199999c06c69c66]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem checked19 : next 32 row18=row19 := by decide +kernel
theorem layer19 : layers 32 19=row19 :=
  (congrArg (next 32) layer18).trans checked19

def row20 : List Nat := [0xc6cc36ccd9accc6c,0x6c669c66730666c6,0xcd999999ccdb1b30,0x673333336671b19a,0x730da70cc06c36ac,0xd9a70da66ac69c06,0x677199cc3719cc00,0xcddb33669db366aa,0xd999db3666c19ccc,0x7333719ccc6b3666,0x669c36999acdc670,0xcc369c3330676cda,0x6b1b1b1aacd9b06c,0xc1b1b1b006731ac6]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem checked20 : next 32 row19=row20 := by decide +kernel
theorem layer20 : layers 32 20=row20 :=
  (congrArg (next 32) layer19).trans checked20

def row21 : List Nat := [0x730dc670cccda730,0xd9a76cda66670d9a,0xcd99b06c69d999ac,0x67331ac6c3733306,0x6c369c36c6c19ccc,0xc69c369c6c6b3666,0xc37199da77303330,0x69db3370dd9a999a,0xccc6a66c66731aac,0x666c0cc6ccd9b006,0x71b36999b19c6ccc,0xdb19c3331b36c666,0x6666669999ab1a70,0xcccccc333301b0da,0xc3699ccda7336c6c,0x69c336670d99c6c6,0xc6676cccccdb06c0,0x6ccdc6666671ac6a,0x70331a9c373330cc,0xda99b0369d999a66]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem checked21 : next 32 row20=row21 := by decide +kernel
theorem layer21 : layers 32 21=row21 :=
  (congrArg (next 32) layer20).trans checked21

def row22 : List Nat := [0x69db06c0da7199c0,0xc371ac6a70db336a,0xcdc6676cd9ab1a70,0x676ccdc67301b0da,0x731a99b067336c6c,0xd9b0331acd99c6c6,0xcccc36c0cccccccc,0x66669c6a66666666,0x66b1a9c36699ac6c,0xcc1b0369cc3306c6,0xdc66670cc69c6730,0x76cccda66c36cd9a,0xc036b31a99c36a70,0x6a9c19b03369c0da]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem checked22 : next 32 row21=row22 := by decide +kernel
theorem layer22 : layers 32 22=row22 :=
  (congrArg (next 32) layer21).trans checked22

def row23 : List Nat := [0xdc6b3066c0cc36cc,0x76c19acc6a669c66,0x71ac6c671b3366c0,0xdb06c6cdb199cc6a,0xc366666ac69c6730,0x69ccccc06c36cd9a,0xccc036b30cccd9ac,0x666a9c19a6667306,0xda703300da70da70,0x70da99aa70da70da,0xc670db3330330ccc,0x6cda71999a99a666,0xddc669ccccdc66c0,0x776cc3666676cc6a]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem checked23 : next 32 row22=row23 := by decide +kernel
theorem layer23 : layers 32 23=row23 :=
  (congrArg (next 32) layer22).trans checked23


end Rule30PackedLag32
#print axioms Rule30PackedLag32.layer23
