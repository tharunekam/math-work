prelude
import PackedLag32Page16

namespace Rule30PackedLag32
open Rule30PackedShoot (layers next)
open Rule30AlignedSection (impossible)

def row24 : List Nat := [0x67336ac6770dc670,0xcd99c06cdda76cda,0x6670da7730330ccc,0xccda70dd9a99a666,0xcc6a9c00cc6a66c0,0x66c036aa66c0cc6a,0xc0cccccc6a66c0cc,0x6a666666c0cc6a66,0xcdb3366666666c6c,0x67199cccccccc6c6]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem checked24 : next 32 row23=row24 := by decide +kernel
theorem layer24 : layers 32 24=row24 :=
  (congrArg (next 32) layer23).trans checked24

def row25 : List Nat := [0x6c36ccd999db06c0,0xc69c66733371ac6a,0xdb1b00671b3330cc,0x71b1aacdb1999a66,0xc6c0cc6c3769da70,0x6c6a66c69dc370da,0x70cc6a6666666c6c,0xda66c0ccccccc6c6,0xdacccddda7333300,0x706667770d9999aa,0x770da70d9999aa70,0xdda70da7333300da,0x6c1b1a70da70d9ac,0xc6b1b0da70da7306]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem checked25 : next 32 row24=row25 := by decide +kernel
theorem layer25 : layers 32 25=row25 :=
  (congrArg (next 32) layer24).trans checked25

def row26 : List Nat := [0x6b3666719ccccc6c,0xc19cccdb366666c6,0xd9aa70676c6666c0,0x7300dacdc6cccc6a,0x673333066676c0cc,0xcd9999acccdc6a66,0xc0dacc6c6c6c6730,0x6a7066c6c6c6cd9a,0xc06c6c6c0ccccccc,0x6ac6c6c6a6666666,0x6c0cc6a6666666c0,0xc6a66c0ccccccc6a,0xccc6a66c369c00cc,0x666c0cc69c36aa66,0xcdcc199db3371b30,0x6766b337199db19a]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem checked26 : next 32 row25=row26 := by decide +kernel
theorem layer26 : layers 32 26=row26 :=
  (congrArg (next 32) layer25).trans checked26

def row27 : List Nat := [0xcc333336670da730,0x6699999ccda70d9a,0x6666c06c67333300,0xcccc6ac6cd9999aa,0xcc6ac67306730ccc,0x66c06cd9acd9a666,0xcdda733333333300,0x6770d999999999aa,0xda733330331aaa70,0x70d9999a99b000da,0xdb0dccccc36c19c0,0x71a7666669c6b36a,0xc6c669c6b1b19ccc,0x6c6cc36c1b1b3666]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem checked27 : next 32 row26=row27 := by decide +kernel
theorem layer27 : layers 32 27=row27 :=
  (congrArg (next 32) layer26).trans checked27

def row28 : List Nat := [0x70369c33337199c0,0xda9c369999db336a,0x6ccccccda66c0ccc,0xc66666670cc6a666,0xc6c677306c369c00,0x6c6cdd9ac69c36aa,0xda7066730ccccccc,0x70daccd9a6666666,0x70667336ac69da70,0xdaccd99c06c370da,0xdb199c369c369c00,0x71b3369c369c36aa,0xc6c0cccccccccccc,0x6c6a666666666666,0xc0ccccccccc000cc,0x6a666666666aaa66,0xd9ac6673366b1a70,0x7306ccd99cc1b0da,0x6730dc6766b36c6c,0xcd9a76cdcc19c6c6]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem checked28 : next 32 row27=row28 := by decide +kernel
theorem layer28 : layers 32 28=row28 :=
  (congrArg (next 32) layer27).trans checked28

def row29 : List Nat := [0x6a99b0369c6b1b00,0xc0331a9c36c1b1aa,0x66676ccccccc36cc,0xcccdc66666669c66,0x670da70cc6cdda70,0xcda70da66c6770da,0x7306c69d9a99b000,0xd9ac6c3730331aaa,0x66c06c69da70da70,0xcc6ac6c370da70da,0xc0ccda666c6c6c6c,0x6a6670ccc6c6c6c6,0x66b1b0331a99b000,0xcc1b1a99b0331aaa,0x7300da70da70da70,0xd9aa70da70da70da,0xdda70da70daaaa70,0x770da70da70000da,0x66c6c6c6c6cccc6c,0xcc6c6c6c6c6666c6,0xcccd999c333366c0,0x666733369999cc6a,0xc3730db1b0dcc0cc,0x69d9a71b1a766a66]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem checked29 : next 32 row28=row29 := by decide +kernel
theorem layer29 : layers 32 29=row29 :=
  (congrArg (next 32) layer28).trans checked29

def row30 : List Nat := [0x6c6c670da70dc670,0xc6c6cda70da76cda,0xdb3371999ac6c0cc,0x7199db33306c6a66,0x69d9acccccccc000,0xc373066666666aaa,0x6cdd9acccc6a66c0,0xc677306666c0cc6a,0xcc6c6a70d9acd9ac,0x66c6c0da73067306,0xc66b3769ccccc000,0x6cc19dc366666aaa,0x6666c0cc6a66c0cc,0xcccc6a66c0cc6a66,0x666c0cc6a66666c0,0xccc6a66c0ccccc6a,0x6c0cc6a66c0000cc,0xc6a66c0cc6aaaa66,0x76c3719cc0cdaa70,0xdc69db366a6700da,0xccccc6b366c6cc6c,0x66666c19cc6c66c6]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem checked30 : next 32 row29=row30 := by decide +kernel
theorem layer30 : layers 32 30=row30 :=
  (congrArg (next 32) layer29).trans checked30

def row31 : List Nat := [0x73067199db3330cc,0xd9acdb3371999a66,0xcccccda70da70000,0x6666670da70daaaa,0xcdb1b30da7333300,0x671b19a70d9999aa,0x6cd9aa66c37336ac,0xc67300cc69d99c06,0xc6c6770d9999aa70,0x6c6cdda7333300da,0xc6cdda7333333300,0x6c6770d9999999aa,0x6770d9999aaaaa70,0xcdda7333300000da,0x7333300daccccc6c,0xd9999aa7066666c6,0xc676c1b0dda666c0,0x6cdc6b1a770ccc6a,0xcd9b19c6cc6c00cc,0x6731b36c66c6aa66,0xda70d99c6cd9a730,0x70da7336c6730d9a,0xc6c6cdccdacd99ac,0x6c6c676670673306]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem checked31 : next 32 row30=row31 := by decide +kernel
theorem layer31 : layers 32 31=row31 :=
  (congrArg (next 32) layer30).trans checked31


end Rule30PackedLag32
#print axioms Rule30PackedLag32.layer31
