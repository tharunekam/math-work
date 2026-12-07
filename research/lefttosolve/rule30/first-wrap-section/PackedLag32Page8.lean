prelude
import PackedLag32Page0

namespace Rule30PackedLag32
open Rule30PackedShoot (layers next)
open Rule30AlignedSection (impossible)

def row8 : List Nat := [0xdaacd9b03699ac6c,0x7006731a9c3306c6,0x7766a9c19a66c06c,0xddcc036b30cc6ac6,0x66676cdcc06c36cc,0xcccdc6766ac69c66,0x673066b3719c3330,0xcd9acc19db36999a,0xd99999999cc36c6c,0x733333333669c6c6,0xdacda70da66b3730,0x70670da70cc19d9a,0x6cd9999999cc19ac,0xc67333333366b306,0xc19c333306c6cc6c,0x6b369999ac6c66c6,0xcccccc19cc330ccc,0x666666b36699a666]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem checked8 : next 32 row7=row8 := by decide +kernel
theorem layer8 : layers 32 8=row8 :=
  (congrArg (next 32) layer7).trans checked8

def row9 : List Nat := [0xcccdb19dc6666730,0x66671b376ccccd9a,0xc006c3666769d9ac,0x6aac69cccdc37306,0xc6c6667666c67730,0x6c6cccdccc6cdd9a,0x70db06c6ccd9b06c,0xda71ac6c66731ac6,0xc369c369c6ccd9ac,0x69c369c36c667306,0x6699b1b19acd99ac,0xcc331b1b30673306,0xda70dab1a769da70,0x70da701b0dc370da]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem checked9 : next 32 row8=row9 := by decide +kernel
theorem layer9 : layers 32 9=row9 :=
  (congrArg (next 32) layer8).trans checked9

def row10 : List Nat := [0xda719cccd99999c0,0x70db36667333336a,0x6c6c19c6cda70ccc,0xc6c6b36c670da666,0xddd9a999999b1b30,0x777303333331b19a,0xd9ac6c6c6cd999c0,0x7306c6c6c673336a,0xcd9a70cda730cccc,0x6730da670d9a6666,0x6a66acd9a71b3730,0xc0cc06730db19d9a,0x66c19acd999c19ac,0xcc6b30673336b306,0xdc6676ccd9a71b30,0x76ccdc66730db19a,0x6676ccdc673336ac,0xccdc6676cd999c06,0x6cccc19cccdb1b30,0xc6666b366671b19a]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem checked10 : next 32 row9=row10 := by decide +kernel
theorem layer10 : layers 32 10=row10 :=
  (congrArg (next 32) layer9).trans checked10

def row11 : List Nat := [0xc0cc3333369c36cc,0x6a6699999c369c66,0x67301b067199da70,0xcd9ab1acdb3370da,0x7306699ac6a66c6c,0xd9acc3306c0cc6c6,0xcccccccccccc19c0,0x666666666666b36a,0x66c6671b336699c0,0xcc6ccdb199cc336a,0xc6766671b1b01b30,0x6cdcccdb1b1ab19a,0x670dab1a70cc19c0,0xcda701b0da66b36a,0xd99999c6c6c19ccc,0x7333336c6c6b3666]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem checked11 : next 32 row10=row11 := by decide +kernel
theorem layer11 : layers 32 11=row11 :=
  (congrArg (next 32) layer10).trans checked11

def row12 : List Nat := [0xdda769c36ccdc670,0x770dc369c6676cda,0xc37331b3066c6730,0x69d99b19acc6cd9a,0xcccda9c06770d9ac,0x6667036acdda7306,0xda70da70da701b00,0x70da70da70dab1aa,0xc369c33067336c6c,0x69c3699acd99c6c6]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem checked12 : next 32 row11=row12 := by decide +kernel
theorem layer12 : layers 32 12=row12 :=
  (congrArg (next 32) layer11).trans checked12

def row13 : List Nat := [0x6c0cdc66733330cc,0xc6a676ccd9999a66,0xdc69c19c06cd99c0,0x76c36b36ac67336a,0x666666b19a730ccc,0xcccccc1b30d9a666]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem checked13 : next 32 row12=row13 := by decide +kernel
theorem layer13 : layers 32 13=row13 :=
  (congrArg (next 32) layer12).trans checked13

def row14 : List Nat := [0x6731ab1aacdb1b00,0xcd9b01b00671b1aa,0xc676cc33306c36cc,0x6cdc66999ac69c66,0xda70dab36a666c6c,0x70da7019c0ccc6c6]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem checked14 : next 32 row13=row14 := by decide +kernel
theorem layer14 : layers 32 14=row14 :=
  (congrArg (next 32) layer13).trans checked14

def row15 : List Nat := [0xdb19dcc006c19ccc,0x71b3766aac6b3666,0x73330dc36acdc670,0xd999a769c0676cda,0xcdb06cccccd9b06c,0x671ac66666731ac6,0xc0cc6ab1aa70d9ac,0x6a66c01b00da7306]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem checked15 : next 32 row14=row15 := by decide +kernel
theorem layer15 : layers 32 15=row15 :=
  (congrArg (next 32) layer14).trans checked15


end Rule30PackedLag32
#print axioms Rule30PackedLag32.layer15
