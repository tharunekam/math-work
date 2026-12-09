prelude
import PackedLag32Page24

namespace Rule30PackedLag32
open Rule30PackedShoot (layers next)
open Rule30AlignedSection (impossible)

def row32 : List Nat := [0xcccdb3699ccccc6c,0x666719c3366666c6,0xc6c6c6a66c0ccccc,0x6c6c6c0cc6a66666,0xc6b3666c0ccccccc,0x6c19ccc6a6666666,0xcdb19999a99c3330,0x671b33330336999a,0x7306c6a6666666c0,0xd9ac6c0ccccccc6a,0xcd9a666c369c00cc,0x6730ccc69c36aa66,0x6c6a6666666666c0,0xc6c0cccccccccc6a,0x69c36aa6670da730,0xc369c00ccda70d9a,0xd999ab371b333300,0x7333019db19999aa,0xcdb066b33370dacc,0x671acc1999da7066,0x71b366730d9aaa70,0xdb19ccd9a73000da,0x6a66c36cd99c0ccc,0xc0cc69c67336a666,0xcd9ac6c6c06c36ac,0x67306c6c6ac69c06]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem checked32 : next 32 row31=row32 := by decide +kernel
theorem layer32 : layers 32 32=row32 :=
  (congrArg (next 32) layer31).trans checked32

def row33 : List Nat := [0xda719c66670da730,0x70db36cccda70d9a,0x7336c6cdda70da70,0xd99c6c6770da70da,0xdb366666666769c0,0x719ccccccccdc36a,0x71b33330331aaa70,0xdb19999a99b000da,0xc69da706676ccc6c,0x6c370daccdc666c6,0x6733333333333300,0xcd999999999999aa,0x7300da70da70dacc,0xd9aa70da70da7066,0x66666699cc369c00,0xcccccc33669c36aa,0xdb3733369c6a6670,0x719d999c36c0ccda,0x6c19a7666666c06c,0xc6b30dcccccc6ac6,0xcc1b0db199c000cc,0x66b1a71b336aaa66,0xdda731ac69c66c6c,0x770d9b06c36cc6c6]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem checked33 : next 32 row32=row33 := by decide +kernel
theorem layer33 : layers 32 33=row33 :=
  (congrArg (next 32) layer32).trans checked33

def row34 : List Nat := [0xc0cc330da66c0ccc,0x6a6699a70cc6a666,0x69c6730ccc6a66c0,0xc36cd9a666c0cc6a,0x6667306c6a66c0cc,0xcccd9ac6c0cc6a66,0x6699999999999b00,0xcc333333333331aa,0xc19c369dc36666c0,0x6b369c3769cccc6a,0xcdc6a6670cd999ac,0x676c0ccda6733306,0x6c369c369c369c00,0xc69c369c369c36aa,0x6666c0cc6a66c06c,0xcccc6a66c0cc6ac6,0x6c6c6cccda99b000,0xc6c6c66670331aaa,0x70da7036c6676ccc,0xda70da9c6ccdc666,0x6b1b1b1a99aa70cc,0xc1b1b1b03300da66,0xcdccc6c6c6c67730,0x67666c6c6c6cdd9a,0x6cc199cc36cccc6c,0xc66b33669c6666c6,0x666c366731ac6730,0xccc69ccd9b06cd9a]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem checked34 : next 32 row33=row34 := by decide +kernel
theorem layer34 : layers 32 34=row34 :=
  (congrArg (next 32) layer33).trans checked34

def row35 : List Nat := [0xcc6cccc6a7066c6c,0x66c6666c0dacc6c6,0xccd99c0da7333300,0x667336a70d9999aa,0xdc671b333300dacc,0x76cdb19999aa7066,0x6ccccccccccccc00,0xc6666666666666aa,0x70369c369c369ccc,0xda9c369c369c3666,0x71acc6c6a71b1b30,0xdb066c6c0db1b19a,0xc6cdda71999c36ac,0x6c6770db33369c06,0xda7066c6770d99ac,0x70dacc6cdda73306,0x730673333769cccc,0xd9acd9999dc36666,0x66c0cccd9a71ac6c,0xcc6a666730db06c6,0x766b366a9c00cc6c,0xdcc19cc036aa66c6,0xdb0dacd9acd999c0,0x71a706730673336a,0x6c6c67306730cccc,0xc6c6cd9acd9a6666,0xc6cdc6c69ccd99c0,0x6c676c6c3667336a,0xda731a71b3730ccc,0x70d9b0db19d9a666]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem checked35 : next 32 row34=row35 := by decide +kernel
theorem layer35 : layers 32 35=row35 :=
  (congrArg (next 32) layer34).trans checked35

def row36 : List Nat := [0x70670dacc6ac6730,0xdacda7066c06cd9a,0x6c69c66c0ccccccc,0xc6c36cc6a6666666,0x6733669c36aa6670,0xcd99cc369c00ccda,0x6cdb36666666c06c,0xc6719ccccccc6ac6,0xc0331a99b0331a70,0x6a99b0331a99b0da,0x66676ccdc6676c6c,0xcccdc6676ccdc6c6,0x66ac67300cc19ccc,0xcc06cd9aa66b3666,0xd9a666c1b1b03330,0x730ccc6b1b1a999a,0x66c06cd999db1b30,0xcc6ac6733371b19a,0xdacc6c6c3719d9ac,0x7066c6c69db37306,0xcd9ac69d99c0da70,0x67306c37336a70da,0x730671b30ccc6c6c,0xd9acdb19a666c6c6,0x673330676c6c36cc,0xcd999acdc6c69c66,0x66c366c19c69da70,0xcc69cc6b36c370da]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem checked36 : next 32 row35=row36 := by decide +kernel
theorem layer36 : layers 32 36=row36 :=
  (congrArg (next 32) layer35).trans checked36

def row37 : List Nat := [0xc06c0ccdaccd99c0,0x6ac6a6670667336a,0xcd9b06cdda70da70,0x6731ac6770da70da,0xc69c6ccdc666c6c0,0x6c36c6676ccc6c6a,0x6719c6c6c6c67730,0xcdb36c6c6c6cdd9a,0x7336670da70d99ac,0xd99ccda70da73306,0xda71ac6c670cd9ac,0x70db06c6cda67306,0x6ccd99c00dab1a70,0xc667336aa701b0da,0x700671b333336c6c,0xdaacdb199999c6c6,0xccc6c6766b3769c0,0x666c6cdcc19dc36a,0xc370dacc19cccccc,0x69da7066b3666666,0xc67730cccccc19c0,0x6cdd9a666666b36a,0xdaccd99c36c19ccc,0x706673369c6b3666,0xc06cd9acccc336ac,0x6ac6730666699c06,0xc3733669da706730,0x69d99cc370dacd9a,0xcccdb3666c6cd9ac,0x666719ccc6c67306,0x6c369d999acdc670,0xc69c373330676cda]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem checked37 : next 32 row36=row37 := by decide +kernel
theorem layer37 : layers 32 37=row37 :=
  (congrArg (next 32) layer36).trans checked37

def row38 : List Nat := [0x71b3730ccc6a66c0,0xdb19d9a666c0cc6a,0xc6b1acd9acd999c0,0x6c1b06730673336a,0x719c67306730cccc,0xdb36cd9acd9a6666,0x66670cc6a66c36ac,0xcccda66c0cc69c06,0x670cccdddb3366c0,0xcda666777199cc6a,0x7333699999dcc0cc,0xd999c33333766a66,0xc006c19c369c6730,0x6aac6b369c36cd9a,0x666719ccccccd9ac,0xcccdb36666667306,0x70d9ac6c66999b00,0xda7306c6cc3331aa,0x73336a70da701b00,0xd999c0da70dab1aa,0xcdb1b333333336cc,0x671b199999999c66,0xc06c69c667336c6c,0x6ac6c36ccd99c6c6,0xcccccda99db30ccc,0x666667033719a666,0xc6c6b1a7067336ac,0x6c6c1b0dacd99c06,0x676cccccccdb06c0,0xcdc666666671ac6a]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem checked38 : next 32 row37=row38 := by decide +kernel
theorem layer38 : layers 32 38=row38 :=
  (congrArg (next 32) layer37).trans checked38

def row39 : List Nat := [0xcc1b1b333300dacc,0x66b1b19999aa7066,0x6766ac69d99c36cc,0xcdcc06c373369c66,0x6b1ac69d99c0da70,0xc1b06c37336a70da,0x6c0da71b19c33300,0xc6a70db1b36999aa,0x719999999cccdacc,0xdb33333336667066,0x6666769c36c6cc6c,0xccccdc369c6c66c6,0xc6c6b1a70da71b30,0x6c6c1b0da70db19a,0x6a6667306ccccc00,0xc0cccd9ac66666aa,0x66c3730670369ccc,0xcc69d9acda9c3666,0x69c33337199dcc00,0xc369999db33766aa,0xccccddb337199ccc,0x666677199db33666,0x719cc369c369c670,0xdb3669c369c36cda,0xd9acc199d99c3330,0x73066b337336999a,0x6c670da70db37300,0xc6cda70da719d9aa,0xdb06c6c6c6c19acc,0x71ac6c6c6c6b3066]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem checked39 : next 32 row38=row39 := by decide +kernel
theorem layer39 : layers 32 39=row39 :=
  (congrArg (next 32) layer38).trans checked39


end Rule30PackedLag32
#print axioms Rule30PackedLag32.layer39
