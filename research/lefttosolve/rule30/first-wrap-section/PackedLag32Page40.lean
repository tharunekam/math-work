prelude
import PackedLag32Page32

namespace Rule30PackedLag32
open Rule30PackedShoot (layers next)
open Rule30AlignedSection (impossible)

def row40 : List Nat := [0xdab3669c36aa6670,0x7019cc369c00ccda,0xc66b36666666c06c,0x6cc19ccccccc6ac6,0x71a773033699b06c,0xdb0dd9a99c331ac6,0x766acdc69c66c0cc,0xdcc0676c36cc6a66,0xc1b1b1b1b0da6670,0x6b1b1b1b1a70ccda,0xc6c6c6676cd9a730,0x6c6c6ccdc6730d9a,0x673019db33719ccc,0xcd9ab37199db3666,0xcc6c6c3730da7000,0x66c6c69d9a70daaa,0x66769c3366667000,0xccdc3699ccccdaaa,0x76ccccccc36c6ccc,0xdc66666669c6c666,0xda70ccc36c1b1a70,0x70da6669c6b1b0da,0xcc3331a99b0330cc,0x66999b0331a99a66,0xc19acd9acd99c06c,0x6b30673067336ac6]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem checked40 : next 32 row39=row40 := by decide +kernel
theorem layer40 : layers 32 40=row40 :=
  (congrArg (next 32) layer39).trans checked40

def row41 : List Nat := [0xd999c6c6c6c67730,0x73336c6c6c6cdd9a,0x6c6671accd99aa70,0xc6ccdb06673300da,0x67006c676cdacc6c,0xcdaac6cdc67066c6,0xcc19cc19cc6a70cc,0x66b366b366c0da66,0x6730670cd99c0ccc,0xcd9acda67336a666,0x6c3766669c6b1a70,0xc69dcccc36c1b0da,0x71b336c1b1b36c6c,0xdb199c6b1b19c6c6,0x706730336a66c000,0xdacd9a99c0cc6aaa,0xc673066666c0cccc,0x6cd9accccc6a6666,0xda676cccda70cccc,0x70cdc66670da6666,0x6cda70da76cd9a70,0xc670da70dc6730da,0x6a66c6ccd99cc0cc,0xc0cc6c6673366a66,0x70369ccccc036a70,0xda9c366666a9c0da,0xdcccdb19a6667730,0x766671b30cccdd9a]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem checked41 : next 32 row40=row41 := by decide +kernel
theorem layer41 : layers 32 41=row41 :=
  (congrArg (next 32) layer40).trans checked41

def row42 : List Nat := [0xcd999ccda66666c0,0x673336670ccccc6a,0x701b0dccdacc6a70,0xdab1a7667066c0da,0x6c373370cccdda70,0xc69d99da666770da,0xdb19a66c69c66c6c,0x71b30cc6c36cc6c6,0xcdc6c6c6673366c0,0x676c6c6ccd99cc6a,0x731b0da76cdcc0cc,0xd9b1a70dc6766a66,0xcc1b1acc19ccd9ac,0x66b1b066b3667306,0x6ac69dc333330000,0xc06c37699999aaaa,0x6671b31b00dacccc,0xccdb19b1aa706666,0xcdb19a70dacc6c6c,0x671b30da7066c6c6,0xc0db06c6c0cc6c6c,0x6a71ac6c6a66c6c6,0xcdb3371999a666c0,0x67199db3330ccc6a,0xdda7306c69c6cc6c,0x770d9ac6c36c66c6]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem checked42 : next 32 row41=row42 := by decide +kernel
theorem layer42 : layers 32 42=row42 :=
  (congrArg (next 32) layer41).trans checked42

def row43 : List Nat := [0x71b1b0db33333300,0xdb1b1a71999999aa,0x6c369999da70dacc,0xc69c333370da7066,0x666b3333373300cc,0xccc199999d99aa66,0x6c6730670cccdacc,0xc6cd9acda6667066,0xccc199db06c6cc6c,0x666b3371ac6c66c6,0x7019ccdab1a71b30,0xdab366701b0db19a,0x70cc1b3666c06c6c,0xda66b19ccc6ac6c6,0x719ccc6a66706730,0xdb3666c0ccdacd9a,0xc6b36a66c06cd9ac,0x6c19c0cc6ac67306,0xccc69d9accd9a730,0x666c373066730d9a]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem checked43 : next 32 row42=row43 := by decide +kernel
theorem layer43 : layers 32 43=row43 :=
  (congrArg (next 32) layer42).trans checked43

def row44 : List Nat := [0x6b366a669c369c00,0xc19cc0cc369c36aa,0x676ccccccc6a6670,0xcdc6666666c0ccda,0xd9b0369c6a66c06c,0x731a9c36c0cc6ac6,0x70dccccccccccc6c,0xda766666666666c6,0xda766666acd9a730,0x70dccccc06730d9a,0xc6cc36c19acd99ac,0x6c669c6b30673306,0xc01b0db3366c19c0,0x6ab1a7199cc6b36a,0xcc6cc1b0daccd9ac,0x66c66b1a70667306,0x70d9b1b30db199c0,0xda731b19a71b336a,0xc6cdc69d999c0ccc,0x6c676c373336a666]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem checked44 : next 32 row43=row44 := by decide +kernel
theorem layer44 : layers 32 44=row44 :=
  (congrArg (next 32) layer43).trans checked44

def row45 : List Nat := [0xcc3333331a99b000,0x66999999b0331aaa,0x666a99b066c67730,0xccc0331acc6cdd9a,0x69cccdc6770d99ac,0xc366676cdda73306,0xc0cda70da70da730,0x6a670da70da70d9a,0xcc6c6c6ccdb199c0,0x66c6c6c6671b336a,0xc0cda70dd99c0ccc,0x6a670da77336a666,0xd9a76cdcccdb1b30,0x730dc6766671b19a,0xdacdab3719a71b30,0x7067019db30db19a,0x6a666b36a66b1b00,0xc0ccc19c0cc1b1aa,0x66c366b199cc36cc,0xcc69cc1b33669c66,0x6733303369c66c6c,0xcd999a99c36cc6c6]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem checked45 : next 32 row44=row45 := by decide +kernel
theorem layer45 : layers 32 45=row45 :=
  (congrArg (next 32) layer44).trans checked45

def row46 : List Nat := [0xc6ccccc06cd999c0,0x6c66666ac673336a,0xcc6c0cc6a66c0ccc,0x66c6a66c0cc6a666,0xdacd9acda66b1b00,0x706730670cc1b1aa,0x6cd9acd999cc36cc,0xc673067333669c66,0xdda66c0ccccdda70,0x770cc6a6666770da,0x66c6a66c69c66c6c,0xcc6c0cc6c36cc6c6,0x666c671a70cc19c0,0xccc6cdb0da66b36a,0x69db06c6c6c19ccc,0xc371ac6c6c6b3666,0xcc6c66999999cc00,0x66c6cc33333366aa,0x770dab1aa7019ccc,0xdda701b00dab3666,0xc676c66b1b0dc670,0x6cdc6cc1b1a76cda,0xdaccdab36999b06c,0x70667019c3331ac6,0x6c369dc331ac6730,0xc69c37699b06cd9a,0x71b1b31b0330d9ac,0xdb1b19b1a99a7306]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem checked46 : next 32 row45=row46 := by decide +kernel
theorem layer46 : layers 32 46=row46 :=
  (congrArg (next 32) layer45).trans checked46

def row47 : List Nat := [0x730da700671b1b00,0xd9a70daacdb1b1aa,0x6cd9999aa7066c6c,0xc67333300dacc6c6,0xd99c06c36999b06c,0x7336ac69c3331ac6,0x6c0dacc6c6c6c0cc,0xc6a7066c6c6c6a66,0xdacdda730330d9ac,0x706770d9a99a7306,0xc6cd99cc6a701b00,0x6c673366c0dab1aa,0x666c019ddb336c6c,0xccc6ab377199c6c6,0x733306cc19db06c0,0xd999ac66b371ac6a,0xccda66699b1b3730,0x6670ccc331b19d9a,0xcdc666769ccd99c0,0x676cccdc3667336a,0xd9b03331b3730ccc,0x731a999b19d9a666,0x66b3666b31b336ac,0xcc19ccc19b199c06]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem checked47 : next 32 row46=row47 := by decide +kernel
theorem layer47 : layers 32 47=row47 :=
  (congrArg (next 32) layer46).trans checked47


end Rule30PackedLag32
#print axioms Rule30PackedLag32.layer47
